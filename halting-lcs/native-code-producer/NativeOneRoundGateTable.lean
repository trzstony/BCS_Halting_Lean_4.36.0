import Mathlib.Computability.Primrec.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix

/-- Empty local-history tags for the two parties, with a natural question. -/
def AliceTag (x : ℕ) : ℕ := Encodable.encode ((0 : ℕ), ([] : List (ℕ × ℕ)), x)
def BobTag (y : ℕ) : ℕ := Encodable.encode ((1 : ℕ), ([] : List (ℕ × ℕ)), y)

def oneRoundTag : ℕ ⊕ ℕ → ℕ := Sum.elim AliceTag BobTag

theorem oneRoundTag_injective : Function.Injective oneRoundTag := by
  rintro (a|a) (b|b) h
  all_goals
    have hh := Encodable.encode_injective (show _ = _ from h)
  · exact congrArg Sum.inl (congrArg (fun t : ℕ × List (ℕ × ℕ) × ℕ => t.2.2) hh)
  · exact False.elim (Nat.zero_ne_one (congrArg Prod.fst hh))
  · exact False.elim (Nat.one_ne_zero (congrArg Prod.fst hh))
  · exact congrArg Sum.inr (congrArg (fun t : ℕ × List (ℕ × ℕ) × ℕ => t.2.2) hh)

noncomputable def gatesOf {d : ℕ} (A B : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ :=
  Function.extend oneRoundTag (Sum.elim A B) (fun _ => 1)

theorem gatesOf_left {d : ℕ} (A B : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    gatesOf A B (AliceTag x) = A x :=
  oneRoundTag_injective.extend_apply _ _ (Sum.inl x)

theorem gatesOf_right {d : ℕ} (A B : ℕ → Matrix (Fin d) (Fin d) ℂ) (y : ℕ) :
    gatesOf A B (BobTag y) = B y :=
  oneRoundTag_injective.extend_apply _ _ (Sum.inr y)

theorem gatesOf_unitary {d : ℕ} (A B : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ x, A x ∈ Matrix.unitaryGroup _ ℂ) (hB : ∀ y, B y ∈ Matrix.unitaryGroup _ ℂ) :
    ∀ j, gatesOf A B j ∈ Matrix.unitaryGroup _ ℂ := by
  classical
  intro j
  unfold gatesOf Function.extend
  split
  · rename_i h
    cases Classical.choose h with
    | inl x => exact hA x
    | inr y => exact hB y
  · exact (Matrix.unitaryGroup _ ℂ).one_mem

end HaltingLCS.NativeAdaptiveTranscript
