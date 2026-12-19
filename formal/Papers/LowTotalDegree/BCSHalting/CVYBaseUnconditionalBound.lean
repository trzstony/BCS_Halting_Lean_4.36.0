module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseUniformStability
public import Papers.LowTotalDegree.BCSHalting.CVYBaseCleanAlignment
import Mathlib.Tactic

/-! Unconditional bounded-length input to the coefficient-one CVY
extension, on the actual cleaned presentation and supported law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVY CVYFullRetainedScore
open scoped BigOperators Matrix.Norms.Frobenius

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

/-- The checked exact four-law stability theorem, restricted to the
literal generator subtype and cleaned relator support. -/
theorem concreteClean_baseBound (hk : 0 < k) :
    BaseBound (fun s : ↑(baseGenerators (concreteInitialVectors k) concreteBaseHeight) => s.val)
      (concreteCleanWord k hk concreteBaseHeight)
      (concreteCleanWeight k hk concreteBaseHeight) concreteBaseConstant := by
  apply clean_baseBound
  intro r hr U h0
  obtain ⟨π, hπ⟩ := @concreteBaseStability (Fin r) _ _ k _ _ ⟨⟨0, hr⟩⟩ hk U h0
  refine ⟨π, ?_⟩
  let S := baseGenerators (concreteInitialVectors k) concreteBaseHeight
  let f : Binary k → ℝ := fun v => hsSq ((U v : Matrix (Fin r) (Fin r) ℂ) -
    (π (label k v) : Matrix (Fin r) (Fin r) ℂ))
  change (𝔼 s : ↑S, f s.val) ≤ _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, sum_coe_sort S f]
  rwa [Finset.expect_eq_sum_div_card] at hπ

end Papers.LowTotalDegree.BCSHalting.CVYBase
