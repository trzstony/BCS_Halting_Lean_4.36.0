import NativeAdaptiveSparseSemantics

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix NativeSequentialUnitaryDensity
open scoped BigOperators

section Reindex
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Changing finite coordinates preserves the physical branch vector and its energy. -/
theorem reindex_mulVec (e : X ≃ Y) (M : Matrix X X ℂ) (v : X → ℂ) :
    (fun i : Y => M.mulVec v (e.symm i)) =
      (fun i j : Y => M (e.symm i) (e.symm j)) *ᵥ (fun j => v (e.symm j)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv e _ _ (fun j => by simp)

theorem reindex_energy (e : X ≃ Y) (v : X → ℂ) :
    energy (fun i : Y => v (e.symm i)) = energy v := by
  unfold energy
  exact (Fintype.sum_equiv e _ _ (fun j => by simp)).symm

theorem reindex_mul (e : X ≃ Y) (A B : Matrix X X ℂ) :
    (A * B).submatrix e.symm e.symm =
      A.submatrix e.symm e.symm * B.submatrix e.symm e.symm := by
  rw [Matrix.submatrix_mul_equiv]

end Reindex

/-- Physical local operation in product basis, with exactly the announced message retained. -/
noncomputable def eventLift (V : Verifier) (w : Input) (d : ℕ) (e : Event) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (V.provers w) → Fin d) (Fin (V.provers w) → Fin d) ℂ :=
  if h : e.2.1 < V.provers w then
    sparseLift (localSelect ⟨e.2.1,h⟩ (fun i : Fin d => decide (i.val % V.answerCount w = e.2.2)))
  else 0

/-- Interpret an untyped sparse entry table as a typed matrix selector. -/
def typedSelect (n d : ℕ) (s : RawStep) (i j : Fin n) : Option (Fin d × Fin d) :=
  ((s.2.getD i []).getD j none).bind fun p =>
    if h : p.1 < d ∧ p.2 < d then some (⟨p.1,h.1⟩,⟨p.2,h.2⟩) else none

theorem typedSelect_step (V : Verifier) (w : Input) (d : ℕ) (e : Event)
    (h : e.2.1 < V.provers w) (i j : Fin (d ^ V.provers w)) :
    typedSelect _ d (V.stepCode (w,d) e) i j =
      localSelect ⟨e.2.1,h⟩ (fun x : Fin d => decide (x.val % V.answerCount w = e.2.2))
        (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := by
  unfold typedSelect
  change ((sparse (d,V.provers w,V.answerCount w,e.2.1,e.2.2)).getD i.val [] |>.getD j.val none).bind _ = _
  rw [sparse_get (p := ⟨e.2.1,h⟩)]
  cases hh : localSelect ⟨e.2.1,h⟩
      (fun x : Fin d => decide (x.val % V.answerCount w = e.2.2))
      (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) with
  | none => rfl
  | some xy => simp [xy.1.isLt,xy.2.isLt]

theorem eventLift_reindex (V : Verifier) (w : Input) (d : ℕ) (e : Event)
    (h : e.2.1 < V.provers w) (U : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin (d ^ V.provers w)) :
    sparseLift (typedSelect _ d (V.stepCode (w,d) e)) U i j =
      eventLift V w d e U (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := by
  rw [sparseLift_apply,typedSelect_step V w d e h]
  simp [eventLift,h]

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.reindex_mulVec
#print axioms HaltingLCS.NativeAdaptiveTranscript.reindex_energy
#print axioms HaltingLCS.NativeAdaptiveTranscript.eventLift_reindex
