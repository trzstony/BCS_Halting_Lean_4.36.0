module

public import Papers.LowTotalDegree.TupleFieldChoice
import Mathlib.Tactic

/-! Linear maps used in the conditional-linearity paragraph. These are the
actual coordinate and line-representative maps; a scheduler composition
theorem requires a separate staged-sampler model. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Matrix LinearMap

variable {F : Type} [Field F] {h n : ℕ}

/-- An address block is read by a coordinate projection. -/
def addressReadoutLinear (a : Fin n → Fin h) : (Fin h → F) →ₗ[F] (Fin n → F) where
  toFun := fun z => z ∘ a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem addressReadoutLinear_apply (a : Fin n → Fin h) (z : Fin h → F) :
    addressReadoutLinear a z = z ∘ a := rfl

/-- For a fixed nonzero direction and nonzero pivot, the fibers are precisely
the affine lines parallel to that direction. -/
theorem representativeLinear_same_fiber (v : Fin h → F) (j : Fin h)
    (hj : v j ≠ 0) (x y : Fin h → F) :
    representativeLinear v j x = representativeLinear v j y ↔ ∃ t : F, x = y + t • v := by
  constructor
  · intro he
    refine ⟨x j / v j - y j / v j, ?_⟩
    have h := congrArg (fun z => z + (x j / v j) • v) he
    simp only [representativeLinear_apply, sub_add_cancel] at h
    have h' : y - (y j / v j) • v + (x j / v j) • v =
        y + (x j / v j - y j / v j) • v := by
      rw [sub_smul]
      abel
    exact h.trans h'
  · rintro ⟨t, rfl⟩
    exact representative_eq_along hj y t

/-- The kernel is the one-dimensional direction subspace. -/
theorem representativeLinear_kernel (v : Fin h → F) (j : Fin h) (hj : v j ≠ 0) :
    (representativeLinear v j).ker = Submodule.span F {v} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  have hh := representativeLinear_same_fiber v j hj x 0
  rw [map_zero] at hh
  simpa only [zero_add, eq_comm] using hh

/-- Binary digit coordinates compatible with the field's prime-field
vector space structure. -/
noncomputable def verifierBinaryCoordinates (h s : ℕ) :
    verifierField h s ≃ₗ[ZMod 2] (Fin (fieldExponent h s) → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2) (verifierField h s)
    (GaloisField.finrank 2 (Nat.ne_of_gt (fieldExponent_pos h s)))).equivFun

/-- The same map is linear over the prime field of the power-of-two
field used by the verifier. -/
noncomputable def binaryLineStage (h s : ℕ)
    (v : Fin h → verifierField h s) (j : Fin h) :
    (Fin h → verifierField h s) →ₗ[ZMod 2] (Fin h → verifierField h s) :=
  (representativeLinear v j).restrictScalars (ZMod 2)

/-- Likewise, the visible coordinate projections used by the five prediction
tags are binary linear. -/
noncomputable def binaryAddressStage (h s : ℕ) (a : Fin n → Fin h) :
    (Fin h → verifierField h s) →ₗ[ZMod 2] (Fin n → verifierField h s) :=
  (addressReadoutLinear a).restrictScalars (ZMod 2)

end Papers.LowTotalDegree.Tuple
