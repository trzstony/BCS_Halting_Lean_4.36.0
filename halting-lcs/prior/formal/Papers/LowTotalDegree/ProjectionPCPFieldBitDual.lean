module

public import Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Parity masks of binary linear maps. The transpose of a surjection
sends every nonzero bit coordinate to a genuine punctured coordinate. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitDual

open Finset Matrix
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

local notation "Bit" => ZMod 2

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def unitBit (i : I) : I → Bit := Pi.single i 1

theorem expand_bits (a : I → Bit) : (∑ i, a i • unitBit i) = a := by
  ext j
  simp [unitBit, Pi.single_apply, mul_ite]

def transpose (L : (I → Bit) →ₗ[Bit] (J → Bit)) (v : J → Bit) : I → Bit :=
  fun i => (L (unitBit i)) ⬝ᵥ v

theorem eval_transpose (L : (I → Bit) →ₗ[Bit] (J → Bit)) (a : I → Bit) (v : J → Bit) :
    (L a) ⬝ᵥ v = a ⬝ᵥ transpose L v := by
  conv_lhs => rw [← expand_bits a]
  rw [map_sum, sum_dotProduct]
  simp only [map_smul, smul_dotProduct, smul_eq_mul]
  rfl

omit [DecidableEq I] in
theorem dot_unit [DecidableEq J] (j : J) (v : J → Bit) : unitBit j ⬝ᵥ v = v j := by
  classical
  simp [unitBit, dotProduct, Pi.single_apply, ite_mul]

omit [Fintype I] in
theorem transpose_injective [Finite I] (L : (I → Bit) →ₗ[Bit] (J → Bit))
    (hL : Function.Surjective L) : Function.Injective (transpose L) := by
  classical
  let _ := Fintype.ofFinite I
  intro v w h
  ext j
  obtain ⟨a, ha⟩ := hL (unitBit j)
  calc
    v j = (L a) ⬝ᵥ v := by rw [ha, dot_unit]
    _ = (L a) ⬝ᵥ w := by rw [eval_transpose, eval_transpose, h]
    _ = w j := by rw [ha, dot_unit]

def transposePoint (L : (I → Bit) →ₗ[Bit] (J → Bit)) (hL : Function.Surjective L)
    (v : Point J Bit) : Point I Bit :=
  ⟨transpose L v.val, fun h =>
    v.property (transpose_injective L hL (h.trans (funext fun _ => (dotProduct_zero _).symm)))⟩

theorem eval_transposePoint (L : (I → Bit) →ₗ[Bit] (J → Bit))
    (hL : Function.Surjective L) (a : I → Bit) (v : Point J Bit) :
    (L a) ⬝ᵥ v.val = a ⬝ᵥ (transposePoint L hL v).val :=
  eval_transpose L a v.val

/-- Represent a scalar linear form by its unique coordinate mask. -/
def formMask (f : (I → Bit) →ₗ[Bit] Bit) : I → Bit :=
  fun i => f (unitBit i)

theorem eval_formMask (f : (I → Bit) →ₗ[Bit] Bit) (a : I → Bit) :
    f a = a ⬝ᵥ formMask f := by
  conv_lhs => rw [← expand_bits a]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, formMask]

omit [Fintype I] in
theorem formMask_ne_zero [Finite I] (f : (I → Bit) →ₗ[Bit] Bit) (a : I → Bit) (ha : f a = 1) :
    formMask f ≠ 0 := by
  let _ := Fintype.ofFinite I
  intro h
  rw [eval_formMask, h, dotProduct_zero] at ha
  exact zero_ne_one ha

omit [Fintype I] in
theorem formMask_ne_of_eval_ne [Finite I] (f g : (I → Bit) →ₗ[Bit] Bit) (a : I → Bit)
    (ha : f a ≠ g a) : formMask f ≠ formMask g := by
  let _ := Fintype.ofFinite I
  intro h
  rw [eval_formMask f a, eval_formMask g a, h] at ha
  exact ha rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitDual

