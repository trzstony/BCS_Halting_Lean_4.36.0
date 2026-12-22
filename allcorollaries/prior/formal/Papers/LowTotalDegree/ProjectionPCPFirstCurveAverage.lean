module

public import Papers.LowTotalDegree.ProjectionPCPFirstLineAveraged
public import Papers.LowTotalDegree.ProjectionPCPFirstCurveChain
public import Papers.LowTotalDegree.ProjectionPCPFieldScore
import Mathlib.Tactic

/-! Average the check-2 alternating chain under the unmodified private
coin law. Its decoded point link uses the exact conditional uniform
point law, and its whole-word link depends only on the original job. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstCurveAverage

open Finset Cslib.Quantum EndToEnd Polynomial
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldScore
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged ProjectionPCPFirstCurveChain
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Score" => Job F m ℓ → F → Pt → F → ℝ

variable (C : Config F m ℓ q)

private theorem expect_mono_real {I : Type} (u : Finset I) {f g : I → ℝ}
    (h : ∀ i ∈ u, f i ≤ g i) : u.expect f ≤ u.expect g := by
  simp only [Finset.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem innerAverage_mono {f g : Score} (h : ∀ j t w u, f j t w u ≤ g j t w u) :
    innerAverage C f ≤ innerAverage C g := by
  unfold innerAverage curveAverage
  apply jobAverage_mono
  intro j
  refine expect_mono_real _ fun t _ => expect_mono_real _ fun w _ => ?_
  exact expect_mono_real _ fun u _ => h j t w u

theorem innerAverage_add (f g : Score) :
    innerAverage C (fun j t w u => f j t w u + g j t w u) =
      innerAverage C f + innerAverage C g := by
  unfold innerAverage curveAverage jobAverage
  simp only [Finset.expect_add_distrib]
  ring

theorem innerAverage_scale (k : ℝ) (f : Score) :
    innerAverage C (fun j t w u => k * f j t w u) = k * innerAverage C f := by
  unfold innerAverage curveAverage jobAverage
  simp only [← Finset.mul_expect]
  ring

theorem innerAverage_job (hq : 4 < Fintype.card F) (f : Job F m ℓ → ℝ) :
    innerAverage (s := s) C (fun j _ _ _ => f j) = jobAverage f := by
  unfold innerAverage curveAverage
  apply congrArg jobAverage
  funext j
  simp_rw [Finset.expect_const (inner_nonempty C hq j), Fintype.expect_const,
    Finset.expect_const (outer_nonempty C hq j)]

theorem innerAverage_point (hq : 4 < Fintype.card F) (f : Job F m ℓ → Pt → ℝ) :
    innerAverage C (fun j t w u => f j (innerPoint C j t w u)) =
      jobAverage (fun j => 𝔼 z : Pt, f j z) := by
  unfold innerAverage curveAverage
  apply congrArg jobAverage
  funext j
  have h (t : F) :
      (𝔼 w : Pt, 𝔼 u ∈ innerAllowed C j, f j (innerPoint C j t w u)) =
        𝔼 z : Pt, f j z := by
    rw [Finset.expect_comm]
    exact inner_point_uniform C hq j t (f j)
  simp_rw [h, Finset.expect_const (outer_nonempty C hq j)]

variable (S : Strategy F m ℓ s ι κ)

def rawSecondLoss (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) : ℝ :=
  innerAverage C (innerReject C S read signs)

def curvePointLoss (Q : Job F m ℓ → POVM (Pt → F) κ) (j : Job F m ℓ) (t : F) (w : Pt)
    (u : F) : ℝ :=
  MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
    (fun a g => (decodeAnswer a).eval u ≠ g (innerPoint C j t w u))

theorem curve_point_average_le (hq : 4 < Fintype.card F)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    innerAverage C (curvePointLoss C S Q) ≤
      3 * (rawSecondLoss C S read signs + jobAverage (pointError S P) +
        jobAverage (pairError S P Q)) := by
  let f (j : Job F m ℓ) (z : Pt) :=
    MixedBlock.prob S.state (P j) (rightPoint S j z) (fun p y => p z ≠ y)
  have h := innerAverage_mono C (fun j t w u => inner_point_chain C S P Q read signs j t w u)
  rw [innerAverage_scale, innerAverage_add, innerAverage_add] at h
  have hPoint : innerAverage C (fun j t w u => f j (innerPoint C j t w u)) =
      jobAverage (pointError S P) := by
    rw [innerAverage_point C hq]
    apply congrArg jobAverage
    funext j
    rw [Fintype.expect_eq_sum_div_card]
    rfl
  change innerAverage C (curvePointLoss C S Q) ≤
    3 * ((rawSecondLoss C S read signs + innerAverage C
      (fun j t w u => f j (innerPoint C j t w u))) +
      innerAverage (s := s) C (fun j _ _ _ => pairError S P Q j)) at h
  rw [hPoint, innerAverage_job C hq] at h
  exact h

end Papers.LowTotalDegree.ProjectionPCPFirstCurveAverage
