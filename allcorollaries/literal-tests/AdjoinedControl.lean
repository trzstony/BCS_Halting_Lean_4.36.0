import RegistryPMF
import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting CVY

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable (q : Root r hr)

theorem adjoined_cost_le (g : Fin (Fintype.card (Label T r hr mark q)) → ℝ)
    (hg : ∀ j, 0 ≤ g j) (a : Label T r hr mark q)
    (ha : a ∈ adjoinedLabels T r hr mark q) :
    g ((registryIndex T r hr mark q).symm a) ≤
      4 * bitRealExpect (registryPMF T r hr mark q) g := by
  let e := registryIndex T r hr mark q
  let i := e.symm a
  let P := registryPMF T r hr mark q
  have hv : (P i).toReal = (actualLabelLaw T r hr mark q a : ℝ) := by
    rw [show P i = ENNReal.ofReal ((actualLabelLaw T r hr mark q (e i) : ℚ) : ℝ) from
      registryPMF_mass T r hr mark q i, ENNReal.toReal_ofReal (by
        exact_mod_cast (actualLabelLaw_pos T r hr mark q (e i)).le)]
    dsimp only [i]
    rw [e.apply_symm_apply]
  have h : (1 : ℝ) / 4 ≤ (P i).toReal := by
    rw [hv]
    have hh : (((1 / 4 : ℚ) : ℝ)) ≤ (actualLabelLaw T r hr mark q a : ℝ) :=
      Rat.cast_le.mpr (actualLabelLaw_adjoined T r hr mark q a ha)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hh
  have hsingle : (P i).toReal * g i ≤ bitRealExpect P g :=
    Finset.single_le_sum (f := fun j => (P j).toReal * g j)
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hg j)) (Finset.mem_univ i)
  have hm := mul_le_mul_of_nonneg_right h (hg i)
  linarith only [hm, hsingle]

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.adjoined_cost_le
