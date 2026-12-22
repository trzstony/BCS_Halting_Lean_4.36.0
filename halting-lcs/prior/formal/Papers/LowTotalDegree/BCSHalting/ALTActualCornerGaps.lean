module

public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
import Mathlib.Tactic

/-! The actual post-peeling corners have the precise scalar gap in
Theorem 4.3, for their literal paired corner unitaries on the original space.
Global assembly and ultraproduct reconstruction are subsequent. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualCornerGaps

open Matrix Round ALTNormalizedCoarea ALTTraceCoverage ALTGreedyCorrection
open ALTPeelAggregate ALTCornerGapFrame ALTCornerUnitarySplit CornerWordTransport
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

structure SplitGap (U : k → unitary M) (e : M) (κ : ℝ) where
  plus : k → CornerUnitary e
  minus : k → CornerUnitary e
  average : ∀ j, (1 / 2 : ℝ) • ((plus j).val + (minus j).val) = e * (U j : M) * e
  plus_cost : ∀ j, ‖(plus j).val - e * (U j : M) * e‖ ^ 2 =
    traceR (e - (e * (U j : M) * e)ᴴ * (e * (U j : M) * e))
  minus_cost : ∀ j, ‖(minus j).val - e * (U j : M) * e‖ ^ 2 =
    traceR (e - (e * (U j : M) * e)ᴴ * (e * (U j : M) * e))
  gap : e ≠ 0 → ∀ X : M, e * X = X → X * e = X →
    (κ ^ 2 / 2 ^ (28 : ℕ)) * (‖X - (X.trace / e.rank) • e‖ ^ 2 / Fintype.card d) ≤
      PairEnergy (fun j => (pairChoose plus minus j).val) X

theorem splitGap_of_local (U : k → unitary M) (e : M) (he : IsProj e)
    (κ : ℝ) (hκ : 0 ≤ κ) (hLoc : LocallyExpands U e (κ / 1024)) :
    Nonempty (SplitGap U e κ) := by
  by_cases h : e = 0
  · choose P N hPN using fun j : k => exists_corner_split (U j) e he
    exact ⟨⟨P, N, fun j => (hPN j).1, fun j => (hPN j).2.1, fun j => (hPN j).2.2,
      fun he0 => (he0 h).elim⟩⟩
  · obtain ⟨P, N, hAv, hp, hn, hGap⟩ :=
      exact_corner_pair_gap U e he h (κ / 1024) (by positivity) hLoc
    refine ⟨⟨P, N, hAv, hp, hn, fun _ X hEX hXE => ?_⟩⟩
    have hNum : (κ / 1024 / 16) ^ 2 = κ ^ 2 / 2 ^ (28 : ℕ) := by ring
    rw [← hNum]
    exact hGap X hEX hXE

theorem actual_corners_with_scalar_gap (U : k → unitary M) (R : M) (κ α η : ℝ) (m : ℕ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (K : CorrectedFamily U R κ α η m) :
    let Q := fun i => (K.partialIsometries i)ᴴ * K.partialIsometries i
    ∃ W : k → unitary M, ∃ ξ : Fin m → ℝ, ∃ Z : Fin m → M,
      (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
        38400 * (Fintype.card k : ℝ) * η ^ 2 ∧
      (∑ i, ξ i) ≤ 86400 * η ^ 2 + 6 * (κ / 512)⁻¹ ^ 2 * η ∧
      (∀ i, IsProj (Z i) ∧ Z i ≤ Q i ∧ Nonempty (SplitGap W (Z i) κ)) ∧
      (∀ i j, i ≠ j → Z i * Z j = 0) ∧
      (∑ i, normalizedEnergy W (Z i)) ≤ (∑ i, ξ i) / 8 ∧
      normalizedTrace (1 - ∑ i, Z i) ≤ 12 * η + 16 * (∑ i, ξ i) / (κ / 1024) := by
  obtain ⟨W, ξ, Z, hEdit, hSum, hZ, hO, hE, hT⟩ :=
    actual_retained_families U R κ α η m hκ hκ' K
  exact ⟨W, ξ, Z, hEdit, hSum, fun i => ⟨(hZ i).1, (hZ i).2.1,
    splitGap_of_local W (Z i) (hZ i).1 κ hκ.le (hZ i).2.2⟩, hO, hE, hT⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualCornerGaps
