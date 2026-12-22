import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitRational

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting CVY.Weighted

noncomputable section

variable {A : Type} (p : PMF A) (hp : HasRationalMass p)

def massRat (a : A) : ℚ≥0 := (hp a).choose

theorem massRat_eq (a : A) : p a = ENNReal.ofReal (massRat p hp a : ℝ) :=
  (hp a).choose_spec

theorem massRat_toReal (a : A) : (p a).toReal = (massRat p hp a : ℝ) := by
  rw [massRat_eq p hp a, ENNReal.toReal_ofReal (by positivity)]

theorem massRat_pos (a : p.support) : 0 < (massRat p hp a.val : ℚ) := by
  by_contra! hn
  have hz : (massRat p hp a.val : ℚ) = 0 := le_antisymm hn (by positivity)
  have hzero : p a.val = 0 := by
    rw [massRat_eq p hp a.val]
    have hre : (massRat p hp a.val : ℝ) = 0 := by exact_mod_cast hz
    rw [hre, ENNReal.ofReal_zero]
  exact a.property hzero

theorem massRat_support_total [Fintype p.support] :
    ∑ a : p.support, (massRat p hp a.val : ℚ) = 1 := by
  classical
  have hpone : ∑ a : p.support, p a.val = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _) (fun a : p.support => p a.val)]
    exact (tsum_subtype_eq_of_support_subset (f := fun a : A => p a) (s := p.support) (fun _ ha => ha)).trans p.tsum_coe
  have hra : (∑ a : p.support, (massRat p hp a.val : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
    simpa only [← massRat_eq p hp] using hpone
  exact_mod_cast hra

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.massRat_toReal
#print axioms HaltingLCS.LiteralTests.massRat_pos
#print axioms HaltingLCS.LiteralTests.massRat_support_total
