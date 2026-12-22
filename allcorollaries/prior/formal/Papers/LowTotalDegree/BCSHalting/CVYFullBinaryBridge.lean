module

public import Papers.LowTotalDegree.BCSHalting.CVYFullRetainedScore
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-! Change coordinates between the literal binary vector space and the
finite field used only to index its characters. Relator words and the
uniform Frobenius defect estimates are unchanged. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullBinaryBridge

open Matrix Finset CVYFullWordWalk CVYFullRetainedScore
open scoped Matrix.Norms.Frobenius

abbrev Binary (k : ℕ) := Fin k → ZMod 2

/-- A basis of the finite field gives a linear, hence additive, coordinate change. -/
def fieldCoordinates (k : ℕ) (hk : 0 < k) : Binary k ≃ₗ[ZMod 2] GaloisField 2 k :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 k)
    (GaloisField.finrank 2 hk.ne')).equivFun.symm

variable {B F A S R : Type} [Ring B] [Ring F]

def groupCoordinates (e : B ≃+ F) : Multiplicative B ≃* Multiplicative F := e.toMultiplicative

@[simp] theorem groupCoordinates_apply (e : B ≃+ F) (x : B) :
    groupCoordinates e (Multiplicative.ofAdd x) = Multiplicative.ofAdd (e x) := rfl

@[simp] theorem groupCoordinates_symm_apply (e : B ≃+ F) (x : B) :
    (groupCoordinates e).symm (Multiplicative.ofAdd (e x)) = Multiplicative.ofAdd x :=
  (groupCoordinates e).symm_apply_apply _

theorem eval_map [Group A] {H : Type} [Group H] (f : A →* H) (gen : S → A) (w : Word S) :
    f (eval gen w) = eval (f ∘ gen) w := by
  induction w with
  | nil => exact map_one f
  | cons a w ih =>
    change f (signed gen a * eval gen w) = signed (f ∘ gen) a * eval (f ∘ gen) w
    rw [map_mul, ih]
    rcases a with ⟨s, b⟩
    cases b
    · rfl
    · rw [show signed gen (s, true) = (gen s)⁻¹ from rfl, map_inv]
      rfl

variable [Fintype S] [Fintype R]
local notation "C" r => Matrix (Fin r) (Fin r) ℂ

theorem baseBound_transport (e : B ≃+ F) (gen : S → B) (words : R → Word S) (ν : R → ℝ) (C₁ : ℝ)
    (h : BaseBound gen words ν C₁) : BaseBound (e ∘ gen) words ν C₁ := by
  intro r U
  obtain ⟨π, hπ⟩ := h r U
  let σ : Multiplicative F →* unitary (C r) := π.comp (groupCoordinates e).symm.toMonoidHom
  refine ⟨σ, ?_⟩
  simpa only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    groupCoordinates_symm_apply] using hπ

end Papers.LowTotalDegree.BCSHalting.CVYFullBinaryBridge
