import NativeRevisionConsequencesTraceBlocks
import Papers.LowTotalDegree.BCSHalting.BaseSlofstraAttainment

/-! Preserve signed permutations through the *existing* two Slofstra
doublings, and the existing numerical flattenFour equivalence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeRevisionConsequencesTraceGadgetSigned
open Classical Matrix
open Papers.LowTotalDegree.BCSHalting
open BaseSlofstraForward BaseSlofstraCompiler BaseGame BaseSpectral
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTraceBlocks
noncomputable section
variable {N : Type} [Fintype N]
local notation "Mat" => Matrix N N ℂ
private def Flat (A : Blocks Mat) : Matrix (Fin 2 × N) (Fin 2 × N) ℂ :=
  Matrix.compRingEquiv (Fin 2) N ℂ A

private theorem flat_diag {A B : Mat} (hA : SignedPermutation A) (hB : SignedPermutation B) :
    SignedPermutation (Flat (diag A B)) := by
  have he : Flat (diag A B) = blockDiag A B := by
    ext ⟨i,x⟩ ⟨j,y⟩
    fin_cases i <;> fin_cases j <;> simp [Flat,BaseSlofstraForward.diag,NativeRevisionConsequencesTraceBlocks.blockDiag]
  rw [he]
  exact diag_signed hA hB

private theorem flat_off {A B : Mat} (hA : SignedPermutation A) (hB : SignedPermutation B) :
    SignedPermutation (Flat (off A B)) := by
  have he : Flat (off A B) = blockOff A B := by
    ext ⟨i,x⟩ ⟨j,y⟩
    fin_cases i <;> fin_cases j <;> simp [Flat,off,blockOff]
  rw [he]
  exact off_signed hA hB

private theorem flat_mul {A B : Blocks Mat} (hA : SignedPermutation (Flat A))
    (hB : SignedPermutation (Flat B)) : SignedPermutation (Flat (A * B)) := by
  unfold Flat at *
  rw [map_mul]
  exact mul_signed hA hB

variable {V C : Type}
private theorem flat_niceVal (c : C → Conjugacy V) (A : V → Mat)
    (hA : ∀ v, SignedPermutation (A v)) (v : NiceVar V C) :
    SignedPermutation (Flat (niceVal c A v)) := by
  cases v
  · exact flat_diag (hA _) (hA _)
  · exact flat_diag (hA _) one_signed
  · exact flat_diag one_signed (hA _)
  · exact flat_off (hA _) (hA _)
  · exact flat_off one_signed one_signed
  · exact flat_mul (flat_diag (hA _) one_signed) (flat_diag one_signed (hA _))

-- entrywise inner flattening is a ring map on the outer 2×2 matrix ring
private def flattenInner (A : Blocks (Blocks Mat)) : Blocks
    (Matrix (Fin 2 × N) (Fin 2 × N) ℂ) :=
  A.map (Matrix.compRingEquiv (Fin 2) N ℂ)

private def twiceFlat (A : Blocks (Blocks Mat)) :
    Matrix (Fin 2 × (Fin 2 × N)) (Fin 2 × (Fin 2 × N)) ℂ :=
  Flat (flattenInner A)

private theorem twice_diag {A B : Blocks Mat} (hA : SignedPermutation (Flat A))
    (hB : SignedPermutation (Flat B)) : SignedPermutation (twiceFlat (diag A B)) := by
  have he : flattenInner (diag A B) = diag (Flat A) (Flat B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [flattenInner,Flat,BaseSlofstraForward.diag]
  unfold twiceFlat
  rw [he]
  exact flat_diag hA hB

private theorem twice_off {A B : Blocks Mat} (hA : SignedPermutation (Flat A))
    (hB : SignedPermutation (Flat B)) : SignedPermutation (twiceFlat (off A B)) := by
  have he : flattenInner (off A B) = off (Flat A) (Flat B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [flattenInner,Flat,off]
  unfold twiceFlat
  rw [he]
  exact flat_off hA hB

private theorem flat_one : SignedPermutation (Flat (1 : Blocks Mat)) := by
  unfold Flat
  rw [map_one]
  refine ⟨Equiv.refl _,fun _ => false,fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply,h,NativeRevisionConsequencesTraceSignedPermutation.sign]

private theorem twice_sixAncilla (A B C : Blocks Mat) (hA : SignedPermutation (Flat A))
    (hB : SignedPermutation (Flat B)) (hC : SignedPermutation (Flat C)) (i : Fin 7) :
    SignedPermutation (twiceFlat (sixAncilla A B C i)) := by
  fin_cases i
  · exact twice_off hA hA
  · exact twice_off flat_one flat_one
  · exact twice_off hB hB
  · exact twice_off (flat_mul hB hA) (flat_mul hA hB)
  · exact twice_diag (flat_mul (flat_mul hB hA) hB) hA
  · exact twice_diag (flat_mul hB hC) flat_one
  · exact twice_diag hB hC

private theorem twice_sixVal {V' C' : Type} (c : C' → Conjugacy V') (A : V' → Blocks Mat)
    (hA : ∀ v, SignedPermutation (Flat (A v))) (v : SixVar V' C') :
    SignedPermutation (twiceFlat (sixVal c A v)) := by
  cases v
  · exact twice_diag (hA _) (hA _)
  · exact twice_sixAncilla _ _ _ (hA _) (hA _) (hA _) _

/-- Both exact compiler variants share the previously checked conjugacy
row proof. This theorem adds the signed-permutation property of their
actual finite matrices before numerical reindexing. -/
theorem compiled_signed {X : Type} [DecidableEq V] [DecidableEq C]
    {D : Layout X V} (c : C → Conjugacy V) (A : Solution D Mat)
    (h : ∀ k, (c k).Holds A.val) (hA : ∀ v, SignedPermutation (A.val v))
    (v : FinalVar V C) : SignedPermutation (twiceFlat ((compiledSolution c A h).val v)) := by
  change SignedPermutation (twiceFlat (sixVal (niceConjugacy c) (niceVal c A.val) v))
  exact twice_sixVal _ _ (flat_niceVal c A.val hA) v

theorem flattenFour_signed {m : ℕ} (A : Blocks (Blocks (M m)))
    (h : SignedPermutation (twiceFlat A)) : SignedPermutation (flattenFour m A) := by
  let e : Fin 2 × (Fin 2 × Fin m) ≃ Fin (4*m) :=
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin m)).symm.trans
      (((Equiv.prodCongr (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (.refl (Fin m)))).trans
        finProdFinEquiv)
  have he : flattenFour m A = (twiceFlat A).submatrix e.symm e.symm := by ext i j; rfl
  rw [he]
  exact reindex_signed e h

end
end HaltingLCS.NativeRevisionConsequencesTraceGadgetSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceGadgetSigned.compiled_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceGadgetSigned.flattenFour_signed
