import NativePackedPOVMDilation
import NativeOneRoundBranch

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
open scoped Kronecker

theorem padded_born {m n : Type} [Fintype m] [Fintype n]
    (E : Matrix m n ℂ) (M : Matrix m m ℂ) (v : n → ℂ) :
    (star (E *ᵥ v) ⬝ᵥ (M *ᵥ (E *ᵥ v))).re = (star v ⬝ᵥ ((Eᴴ * (M * E)) *ᵥ v)).re := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

def packedState (d a : ℕ) (b0 : Fin a) (v : Fin d × Fin d → ℂ) :
    Fin (d*a) × Fin (d*a) → ℂ :=
  (packedEmbed d a b0 ⊗ₖ packedEmbed d a b0) *ᵥ v

theorem packedState_energy (d a : ℕ) (b0 : Fin a) (v : Fin d × Fin d → ℂ) :
    energy (packedState d a b0 v) = energy v := by
  unfold packedState
  rw [energy_mulVec_kraus,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    packedEmbed_isometry,Matrix.one_kronecker_one, Matrix.one_mulVec,← energy_born]

theorem packedState_born (d a : ℕ) (b0 : Fin a) (v : Fin d × Fin d → ℂ)
    (A B : Matrix (Fin (d*a)) (Fin (d*a)) ℂ) :
    (star (packedState d a b0 v) ⬝ᵥ ((A ⊗ₖ B) *ᵥ packedState d a b0 v)).re =
      (star v ⬝ᵥ ((((packedEmbed d a b0)ᴴ * (A * packedEmbed d a b0)) ⊗ₖ
        ((packedEmbed d a b0)ᴴ * (B * packedEmbed d a b0))) *ᵥ v)).re := by
  unfold packedState
  rw [padded_born,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

end HaltingLCS.NativeSequentialUnitaryDensity

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.packedState_born
