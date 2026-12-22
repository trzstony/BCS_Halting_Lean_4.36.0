import NativeSequentialInstrumentDilation
import Mathlib.Data.Matrix.Block

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeSequentialLocalPadding

open Matrix
open scoped BigOperators
noncomputable section

variable {d e A : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype A] [DecidableEq A]

def extended (a₀ : A) (K : A → Matrix d d ℂ) (a : A) : Matrix (d ⊕ e) (d ⊕ e) ℂ :=
  Matrix.fromBlocks (K a) 0 0 (if a = a₀ then 1 else 0)

def embed (v : d → ℂ) : (d ⊕ e) → ℂ := Sum.elim v (fun _ => 0)

theorem extended_vec (a₀ : A) (K : A → Matrix d d ℂ) (a : A) (v : d → ℂ) :
    (extended (e := e) a₀ K a) *ᵥ embed v = embed (K a *ᵥ v) := by
  rw [extended,embed,Matrix.fromBlocks_mulVec]
  funext i
  cases i <;> by_cases h : a = a₀ <;> simp [embed,h]

theorem extended_normalized (a₀ : A) (K : A → Matrix d d ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) :
    ∑ a, (extended (e := e) a₀ K a)ᴴ * extended a₀ K a = 1 := by
  classical
  have hb (a : A) :
      (extended (e := e) a₀ K a)ᴴ * extended a₀ K a =
        Matrix.fromBlocks ((K a)ᴴ * K a) 0 0 (if a = a₀ then 1 else 0) := by
    by_cases h : a = a₀ <;> simp [extended,h,Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose]
  simp_rw [hb]
  rw [← Matrix.fromBlocks_one (l := d) (m := e) (α := ℂ)]
  ext (i|i) (j|j)
  · simpa using congrArg (fun M : Matrix d d ℂ => M i j) hK
  · simp
  · simp
  · simp [Matrix.ite_apply]

end
end HaltingLCS.NativeSequentialLocalPadding

#print axioms HaltingLCS.NativeSequentialLocalPadding.extended_vec
#print axioms HaltingLCS.NativeSequentialLocalPadding.extended_normalized
