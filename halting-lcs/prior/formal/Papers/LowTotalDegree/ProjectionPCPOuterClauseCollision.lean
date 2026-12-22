module

public import Papers.LowTotalDegree.ProjectionPCPOuterClauseChain
public import Papers.LowTotalDegree.ProjectionPCPMixedCollision
import Mathlib.Tactic

/-! The final comparison detects global- and inner-decoder disagreement
as disagreement of univariate restrictions along the actual clause
curve. Agreement as polynomials includes the three omitted nodes. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPOuterClauseCollision

open Matrix Cslib.Quantum Polynomial EndToEnd Finset
open BCSHalting CVY RecoveryDistance
open ProjectionPCPCurves ProjectionPCPCurveRestriction
open ProjectionPCPFieldCurves ProjectionPCPFieldSampler
open ProjectionPCPFirstLineDecode ProjectionPCPFirstCurveCollision
open ProjectionPCPSecondLineDecode ProjectionPCPOuterClauseChain ProjectionPCPMixedCollision
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Outer" => (Fin m → F)

variable (C : Config F m ℓ q)

theorem outer_rep {D : ℕ} {g : Outer → F} (h : g ∈ code F m D) :
    ∃ U : MvPolynomial (Fin m) F, U.totalDegree ≤ D ∧
      ∀ x, g x = MvPolynomial.eval x U := by
  simpa only [EndToEnd.code, mem_filter, mem_univ, true_and] using h

def outerPolynomial (D : ℕ) (g : Outer → F) : MvPolynomial (Fin m) F :=
  if h : g ∈ code F m D then Classical.choose (outer_rep h) else 0

theorem outerPolynomial_degree (D : ℕ) (g : Outer → F) :
    (outerPolynomial D g).totalDegree ≤ D := by
  unfold outerPolynomial
  split_ifs with h
  · exact (Classical.choose_spec (outer_rep h)).1
  · simp

theorem eval_outerPolynomial {D : ℕ} {g : Outer → F} (h : g ∈ code F m D) (x : Outer) :
    MvPolynomial.eval x (outerPolynomial D g) = g x := by
  rw [outerPolynomial, dite_eq_left h]
  exact ((Classical.choose_spec (outer_rep h)).2 x).symm

def innerPoly (f : Pt → F) : F[X] :=
  momentRestrict s (selectedPolynomial f)

def outerPoly (s : ℕ) (i : Fin ℓ) (w : Outer) (g : Outer → F) : F[X] :=
  restrict (outerCurve C (.inr (i, w))) (outerPolynomial (outerDegree s) g)

theorem innerPoly_degree (f : Pt → F) : (innerPoly f).natDegree ≤ outerDegree s :=
  momentRestrict_natDegree_le _ (selected_degree f)

theorem outerPoly_degree (i : Fin ℓ) (w : Outer) (g : Outer → F) :
    (outerPoly C s i w g).natDegree ≤ 3 * outerDegree s := by
  rw [Nat.mul_comm]
  exact natDegree_restrict_le _ 3 (ProjectionPCPFieldPerfect.outerDegree C (.inr (i, w)))
    _ _ (outerPolynomial_degree _ g)

theorem innerPoly_eval {f : Pt → F} (hf : f ∈ code F s s) (t : F) :
    (innerPoly f).eval t = f (moment s t) := by
  rw [innerPoly, eval_momentRestrict]
  exact eval_selected hf _

theorem outerPoly_eval {g : Outer → F} (hg : g ∈ code F m (outerDegree s))
    (i : Fin ℓ) (w : Outer) (t : F) :
    (outerPoly C s i w g).eval t = g (outerPoint C (.inr (i, w)) t) := by
  rw [outerPoly, eval_restrict]
  exact eval_outerPolynomial hg _

variable (S : Strategy F m ℓ s ι κ)

def finalPolyMismatch (P : Job F m ℓ → POVM (Pt → F) ι)
    (B : POVM (Outer → F) κ) (i : Fin ℓ) (w : Outer) : ℝ :=
  MixedBlock.prob S.state (P (.inr (i, w))) B (fun f g => innerPoly f ≠ outerPoly C s i w g)

theorem outer_poly_collision (P : Job F m ℓ → POVM (Pt → F) ι)
    (B : POVM (Outer → F) κ)
    (hP : ∀ j f, f ∉ code F s s → (P j).effect f = 0)
    (hB : ∀ g, g ∉ code F m (outerDegree s) → B.effect g = 0)
    (hRoom : 6 * outerDegree s ≤ Fintype.card F - 3)
    (hRoom' : 3 < Fintype.card F) (i : Fin ℓ) (w : Outer) :
    finalPolyMismatch C S P B i w ≤
      2 * (𝔼 t ∈ outside C.outerNodes, wholeOuterCompare C S P B i w t) := by
  let j : Job F m ℓ := .inr (i, w)
  let u := outside C.outerNodes
  have he : u.card = Fintype.card F - 3 := card_outside _ C.outerInjective
  have hn : u.Nonempty := card_pos.mp (by rw [he]; exact Nat.sub_pos_of_lt hRoom')
  have hd : 2 * (3 * outerDegree s) ≤ u.card := by omega
  have hColl := prob_polynomial_collision S.positive (P j) B u hn innerPoly (outerPoly C s i w)
    (3 * outerDegree s) (fun f => (innerPoly_degree f).trans (by omega)) (outerPoly_degree C i w) hd
  apply hColl.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Finset.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun t _ => ?_
  apply Tuple.prob_mono_supported S.positive
  intro f g hf hg hbad
  have hfc : f ∈ code F s s := by by_contra h; exact hf (hP _ _ h)
  have hgc : g ∈ code F m (outerDegree s) := by by_contra h; exact hg (hB _ h)
  simpa only [innerPoly_eval hfc, outerPoly_eval C hgc] using hbad

end Papers.LowTotalDegree.ProjectionPCPOuterClauseCollision
