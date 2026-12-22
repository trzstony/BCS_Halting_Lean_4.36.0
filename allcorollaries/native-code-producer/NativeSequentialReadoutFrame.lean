import NativeSequentialSparseLift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix

noncomputable section
variable {P n : Type*} [Fintype P] [DecidableEq P] [Fintype n] [DecidableEq n]

def tensorFrame (f : P → n ≃ n) : (P → n) ≃ (P → n) where
  toFun i := fun p => f p (i p)
  invFun i := fun p => (f p).symm (i p)
  left_inv i := by funext p; simp
  right_inv i := by funext p; simp

/-- Independent row and column reindexings preserve the local unitarity condition. -/
theorem unitary_submatrix_two (M : Matrix n n ℂ) (hM : M ∈ Matrix.unitaryGroup n ℂ)
    (out inp : n ≃ n) : M.submatrix out inp ∈ Matrix.unitaryGroup n ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (M.submatrix out inp)ᴴ * M.submatrix out inp = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    show Mᴴ * M = 1 from Matrix.mem_unitaryGroup_iff'.mp hM]
  ext i j
  simp [Matrix.one_apply]

/-- Only the active prover changes its coordinate frame. The gate expressed
between input/output frames is the same physical local gate. -/
theorem localLift_submatrix_frames (p : P) (out : n → Bool)
    (M : Matrix n n ℂ) (f : P → n ≃ n) (g : n ≃ n) :
    (sparseLift (localSelect p out) M).submatrix
      (tensorFrame (Function.update f p g)) (tensorFrame f) =
    sparseLift (localSelect p (out ∘ g)) (M.submatrix g (f p)) := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply,localLift_apply]
  change (if out ((Function.update f p g) p (i p)) = true ∧
      (∀ q, q ≠ p → (Function.update f p g) q (i q) = f q (j q)) then
      M ((Function.update f p g) p (i p)) (f p (j p)) else 0) = _
  simp only [Function.update_self, Function.update_of_ne, Function.comp_apply]
  have hh : (∀ q, q ≠ p → (Function.update f p g) q (i q) = f q (j q)) ↔
      (∀ q, q ≠ p → i q = j q) := by
    refine ⟨fun h q hq => (f q).injective (by simpa [Function.update_of_ne hq] using h q hq),
      fun h q hq => by simpa [Function.update_of_ne hq] using congrArg (f q) (h q hq)⟩
  simp only [hh]

abbrev FramedGate (P n : Type*) := P × (n ≃ n) × (n → Bool) × Matrix n n ℂ

def pathFrame (f : P → n ≃ n) : List (FramedGate P n) → P → n ≃ n
  | [] => f
  | (p,g,_,_)::l => Function.update (pathFrame f l) p g

def originalFramePath : List (FramedGate P n) → Matrix (P → n) (P → n) ℂ
  | [] => 1
  | (p,_,out,M)::l => sparseLift (localSelect p out) M * originalFramePath l

def movedFramePath (f : P → n ≃ n) : List (FramedGate P n) → Matrix (P → n) (P → n) ℂ
  | [] => 1
  | (p,g,out,M)::l =>
    sparseLift (localSelect p (out ∘ g)) (M.submatrix g (pathFrame f l p)) *
      movedFramePath f l

theorem movedFramePath_eq (f : P → n ≃ n) (l : List (FramedGate P n)) :
    movedFramePath f l =
      (originalFramePath l).submatrix (tensorFrame (pathFrame f l)) (tensorFrame f) := by
  induction l with
  | nil =>
    simp only [movedFramePath,originalFramePath,pathFrame]
    ext i j
    simp [Matrix.one_apply]
  | cons e l ih =>
    rcases e with ⟨p,g,out,M⟩
    rw [movedFramePath,originalFramePath,pathFrame,ih,← localLift_submatrix_frames,
      Matrix.submatrix_mul_equiv]

theorem movedFramePath_normSq (f : P → n ≃ n) (l : List (FramedGate P n))
    (v : (P → n) → ℂ) :
    (∑ i, Complex.normSq ((movedFramePath f l *ᵥ (v ∘ tensorFrame f)) i)) =
      ∑ i, Complex.normSq ((originalFramePath l *ᵥ v) i) := by
  rw [movedFramePath_eq, Matrix.submatrix_mulVec_equiv]
  have h : (v ∘ tensorFrame f) ∘ (tensorFrame f).symm = v := by
    funext i
    simp [Function.comp_apply]
  rw [h]
  exact (tensorFrame (pathFrame f l)).sum_comp
    (fun i => Complex.normSq ((originalFramePath l *ᵥ v) i))

end
end HaltingLCS.NativeSequentialUnitaryDensity

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.unitary_submatrix_two
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.movedFramePath_eq

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.movedFramePath_normSq
