import NativeRevisionConsequencesTraceSignedPermutation

/-! Block diagonal and block anti-diagonal preservation, the only block
matrix forms used by the two Slofstra doublings in the prior compiler. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesTraceBlocks
open Classical Matrix
open NativeRevisionConsequencesTraceSignedPermutation

variable {N : Type} [Fintype N]

private def blockPerm (p q : Equiv.Perm N) : Equiv.Perm (Fin 2 × N) where
  toFun x := (x.1, if x.1 = 0 then p x.2 else q x.2)
  invFun x := (x.1, if x.1 = 0 then p.symm x.2 else q.symm x.2)
  left_inv x := by rcases x with ⟨i,x⟩; fin_cases i <;> simp
  right_inv x := by rcases x with ⟨i,x⟩; fin_cases i <;> simp

private def firstSwap : Equiv.Perm (Fin 2 × N) :=
  (Equiv.swap 0 1).prodCongr (Equiv.refl N)

def blockDiag (A B : Matrix N N ℂ) : Matrix (Fin 2 × N) (Fin 2 × N) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then (if i.1 = 0 then A else B) i.2 j.2 else 0

def blockOff (A B : Matrix N N ℂ) : Matrix (Fin 2 × N) (Fin 2 × N) ℂ :=
  Matrix.of fun i j => if i.1 ≠ j.1 then (if i.1 = 0 then A else B) i.2 j.2 else 0

omit [Fintype N] in
theorem diag_signed {A B : Matrix N N ℂ} (hA : SignedPermutation A) (hB : SignedPermutation B) :
    SignedPermutation (blockDiag A B) := by
  obtain ⟨p,s,hs⟩ := hA
  obtain ⟨q,t,ht⟩ := hB
  refine ⟨blockPerm p q,fun i => if i.1 = 0 then s i.2 else t i.2,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;> simp [blockDiag,blockPerm,hs,ht]

omit [Fintype N] in
theorem off_signed {A B : Matrix N N ℂ} (hA : SignedPermutation A) (hB : SignedPermutation B) :
    SignedPermutation (blockOff A B) := by
  obtain ⟨p,s,hs⟩ := hA
  obtain ⟨q,t,ht⟩ := hB
  refine ⟨(blockPerm p q).trans firstSwap,fun i => if i.1 = 0 then s i.2 else t i.2,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;> simp [blockOff,blockPerm,firstSwap,hs,ht]

end HaltingLCS.NativeRevisionConsequencesTraceBlocks
#print axioms HaltingLCS.NativeRevisionConsequencesTraceBlocks.diag_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceBlocks.off_signed
