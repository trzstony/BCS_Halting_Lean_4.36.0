module
public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCircuitGerms
public import Mathlib.Algebra.CharP.Algebra

/-! Characteristic two survives the proper-filter algebraic quotient and
its subring of bounded-depth gate sequences. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic

open Filter

variable {I R : Type} [Ring R] [CharP R 2] (l : Filter I) [l.NeBot]

theorem germ_charP : CharP (Germ l R) 2 where
  cast_eq_zero_iff n := by
    change ((fun _ : I => (n : R)) : Germ l R) = (fun _ : I => (0 : R)) ↔ 2 ∣ n
    rw [Germ.coe_eq]
    constructor
    · intro h
      exact (CharP.cast_eq_zero_iff R 2 n).mp h.exists.choose_spec
    · intro h
      exact Eventually.of_forall fun _ => (CharP.cast_eq_zero_iff R 2 n).mpr h

theorem subring_charP (B : Subring (Germ l R)) : CharP B 2 := by
  let _ : CharP (Germ l R) 2 := germ_charP l
  exact (B.subtype.charP_iff B.subtype_injective 2).2 inferInstance

end Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic
