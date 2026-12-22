module

public import Papers.LowTotalDegree.BCSHalting.ConcreteVerifierPerfect
import Mathlib.Tactic

/-! Operator completeness for the binary comparison-only game. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison

open Matrix QuantumParallelRepetition ComparisonRowSampling AffineGameReuse
open ProjectiveLegalRows ConcreteVerifierPerfect
open scoped BigOperators

def bitPhase (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

private theorem bitPhase_add (a b : ZMod 2) :
    bitPhase (a + b) = bitPhase a * bitPhase b := by
  have h (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [bitPhase, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem bitPhase_star (a : ZMod 2) : star (bitPhase a) = bitPhase a := by
  by_cases h : a = 0 <;> simp [bitPhase, h]

private theorem bitPhase_sq (a : ZMod 2) : bitPhase a * bitPhase a = 1 := by
  by_cases h : a = 0 <;> simp [bitPhase, h]

private theorem observe_push {A B : Type} [Fintype A] [Fintype B] {m : ℕ}
    (P : POVM A (Fin m)) (f : A → B) (g : B → ℂ) :
    observe (OutcomeRelabel.pushPOVM P f) g = observe P (g ∘ f) := by
  classical
  unfold observe
  change (∑ b, g b • ∑ a ∈ Finset.univ.filter (fun a => f a = b), P.effect a) = _
  simp only [Finset.smul_sum]
  rw [← Finset.sum_fiberwise Finset.univ f (fun a => (g ∘ f) a • P.effect a)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp ha).2]

variable {X Y : Type} [Fintype X] [Fintype Y] {k b m : ℕ}
variable {D : Data X Y k}

abbrev rowLinear (D : Data X Y k) (b : ℕ) :=
  paddedLinear (F := ZMod 2) (b := b) D

private theorem padded_affine (hb : ∀ x, D.width x ≤ b) (x : X) (y : Y)
    (a : Fin (D.width x) → ZMod 2) :
    (rowLinear D b x y).mulVec (padBits a) + D.offset x y = D.signedAnswer x y a := by
  funext i
  rw [Pi.add_apply, paddedLinear_mulVec D hb]
  simp [Data.signedAnswer, padBits]

private theorem row_bit_identity
    (L : Matrix (Fin k) (Fin b) (ZMod 2)) (a h : Fin b → ZMod 2)
    (s c : Fin k → ZMod 2) :
    h ⬝ᵥ a + (h + L.transpose.mulVec s) ⬝ᵥ a +
      s ⬝ᵥ (L.mulVec a + c) = c ⬝ᵥ s := by
  rw [add_dotProduct, dotProduct_add,
    ← Matrix.dotProduct_transpose_mulVec L a s, dotProduct_comm (L.transpose.mulVec s) a]
  rw [CharTwo.add_cancel_left, CharTwo.add_cancel_left, dotProduct_comm s c]

/-- Reflections on the same finite-dimensional space as the affine
projectors. X and D are disjoint names, not different measurements. -/
noncomputable def reflectionFamily (P : AffineProjectors D m) :
    Key X Y (ZMod 2) b k → Matrix (Fin m) (Fin m) ℂ
  | .inl (x, h) => observe (P.left x) (fun a => bitPhase (h ⬝ᵥ padBits a))
  | .inr (.inl (x, h)) => observe (P.left x) (fun a => bitPhase (h ⬝ᵥ padBits a))
  | .inr (.inr (y, s)) => observe (P.right y) (fun a => bitPhase (s ⬝ᵥ a))

theorem reflectionFamily_hermitian (P : AffineProjectors D m)
    (j : Key X Y (ZMod 2) b k) : (reflectionFamily P j).IsHermitian := by
  rcases j with ⟨x, h⟩ | ⟨x, h⟩ | ⟨y, s⟩
  all_goals exact observe_hermitian _ _ (fun _ => bitPhase_star _)

theorem reflectionFamily_square (P : AffineProjectors D m)
    (j : Key X Y (ZMod 2) b k) : reflectionFamily P j * reflectionFamily P j = 1 := by
  rcases j with ⟨x, h⟩ | ⟨x, h⟩ | ⟨y, s⟩
  · exact observe_square _ (P.left_proj x) _ (fun _ => bitPhase_sq _)
  · exact observe_square _ (P.left_proj x) _ (fun _ => bitPhase_sq _)
  · exact observe_square _ (P.right_proj y) _ (fun _ => bitPhase_sq _)

private def rowReadout (D : Data X Y k) (w : Row X Y (ZMod 2) b k)
    (i : Fin 3) (a : Fin (D.width w.1.1) → ZMod 2) : ZMod 2 :=
  if i = 0 then w.2.1 ⬝ᵥ padBits a
  else if i = 1 then
    (w.2.1 + (rowLinear D b w.1.1 w.1.2).transpose.mulVec w.2.2) ⬝ᵥ padBits a
  else w.2.2 ⬝ᵥ D.signedAnswer w.1.1 w.1.2 a

private theorem row_reflection (P : AffineProjectors D m) (w : Row X Y (ZMod 2) b k)
    (hw : 0 < D.weight w.1.1 w.1.2) (i : Fin 3) :
    reflectionFamily P (name (rowLinear D b) w i) =
      observe (P.left w.1.1) (fun a => bitPhase (rowReadout D w i a)) := by
  rcases w with ⟨⟨x,y⟩,h,s⟩
  fin_cases i
  · simp [name, reflectionFamily, rowReadout]
  · simp [name, reflectionFamily, rowReadout]
  · simp [name, reflectionFamily, rowReadout]
    rw [P.marginal x y hw, observe_push]
    rfl

/-- Every supported row has commuting reflections and exact parity, the
operator-solution condition (not just an attained-value-one assertion). -/
theorem row_operator_solution (hb : ∀ x, D.width x ≤ b) (P : AffineProjectors D m)
    (w : Row X Y (ZMod 2) b k) (hw : 0 < D.weight w.1.1 w.1.2) :
    let U := fun i => reflectionFamily P (name (rowLinear D b) w i)
    (∀ i j, Commute (U i) (U j)) ∧
      U 0 * U 1 * U 2 =
        (signBit (ComparisonFiberGame.rhs D (1 : ZMod 2) w) : ℂ) • 1 := by
  dsimp only
  constructor
  · intro i j
    rw [row_reflection P w hw i, row_reflection P w hw j]
    exact observe_commute _ (P.left_proj _) _ _
  · rw [row_reflection P w hw 0, row_reflection P w hw 1, row_reflection P w hw 2]
    refine observe_parity _ (P.left_proj _) _ _ _ _ fun a _ => ?_
    rw [← bitPhase_add, ← bitPhase_add]
    simp only [ComparisonFiberGame.rhs, one_smul, Algebra.algebraMap_self_apply,
      comparisonRhs, Algebra.trace_self_apply]
    rcases w with ⟨⟨x,y⟩,h,s⟩
    change bitPhase (h ⬝ᵥ padBits a +
        (h + (rowLinear D b x y).transpose.mulVec s) ⬝ᵥ padBits a +
        s ⬝ᵥ D.signedAnswer x y a) = _
    rw [← padded_affine hb x y a, row_bit_identity]
    by_cases hc : D.offset x y ⬝ᵥ s = 0 <;> simp [bitPhase, signBit, hc]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison
