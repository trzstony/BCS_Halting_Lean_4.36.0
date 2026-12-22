module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCompleteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! The field-symbol block really has one binary functional per field
element, with exact half-distance. Uses a translate by the inverse of
the difference, rather than enumerating functional values. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset CVY

variable {F : Type} [Field F] [Algebra Bit F]

def binaryRead (b : Bit) : Bool := decide (b = 1)

theorem binaryRead_injective : Function.Injective binaryRead := by
  intro a b
  fin_cases a <;> fin_cases b <;> intro hh
  · rfl
  · change false = true at hh
    contradiction
  · change true = false at hh
    contradiction
  · rfl

theorem existsFieldRead : ∃ lambda : F →ₗ[Bit] Bit, lambda 1 = 1 :=
  Module.Projective.exists_dual_eq_one Bit (one_ne_zero : (1 : F) ≠ 0)

def fieldEncode (lambda : F →ₗ[Bit] Bit) (b : F) : F →ₗ[Bit] Bit :=
  lambda.comp (LinearMap.mulLeft Bit b)

theorem fieldEncode_value (lambda : F →ₗ[Bit] Bit) (b x : F) :
    fieldEncode lambda b x = lambda (b * x) := rfl

variable [Fintype F]

theorem fieldEncode_half (lambda : F →ₗ[Bit] Bit) (hl : lambda 1 = 1) (x y : F) (hxy : x ≠ y) :
    2 * hammingDist (fun b => binaryRead (fieldEncode lambda b x))
      (fun b => binaryRead (fieldEncode lambda b y)) = Fintype.card F := by
  classical
  let s (b : F) := binaryRead (fieldEncode lambda b x) ≠ binaryRead (fieldEncode lambda b y)
  let a := (x - y)⁻¹
  have hs (b : F) : s b ↔ lambda (b * (x - y)) ≠ 0 := by
    rw [mul_sub, map_sub, sub_ne_zero]
    exact binaryRead_injective.ne_iff
  have hflip (b : F) : s (b + a) ↔ ¬s b := by
    rw [hs, hs, add_mul, map_add, show a * (x - y) = 1 from
      inv_mul_cancel₀ (sub_ne_zero.mpr hxy), hl]
    exact (show ∀ b : Bit, b + 1 ≠ 0 ↔ ¬ b ≠ 0 by decide) _
  let swap : { b : F // ¬s b } ≃ { b : F // s b } :=
    { toFun := fun b => ⟨b.val + a, (hflip b.val).mpr b.property⟩
      invFun := fun b => ⟨b.val - a, (hflip (b.val - a)).mp
        (by simpa only [sub_add_cancel] using b.property)⟩
      left_inv := fun b => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun b => Subtype.ext (sub_add_cancel _ _) }
  have hcard := Fintype.card_congr swap
  rw [Fintype.card_subtype, Fintype.card_subtype] at hcard
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset F)) s
  rw [card_univ, hcard, ← two_mul] at hsum
  exact hsum

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
