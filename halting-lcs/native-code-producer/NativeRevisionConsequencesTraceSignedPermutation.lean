import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! Signed permutation matrices are closed under all algebraic operations
used by the finite positive model (product, signs, tensor, reindex).
No arbitrary finite-dimensional reflection is asserted to be signed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation
open Classical Matrix
open scoped Kronecker
variable {N M : Type} [Fintype N] [Fintype M]

def sign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

@[simp] theorem sign_not (a : Bool) : sign (!a) = -sign a := by
  cases a <;> norm_num [sign]

def SignedPermutation (A : Matrix N N ℂ) : Prop :=
  ∃ (p : Equiv.Perm N) (s : N → Bool), ∀ i j,
    A i j = if p i = j then sign (s i) else 0

theorem one_signed : SignedPermutation (1 : Matrix N N ℂ) := by
  refine ⟨Equiv.refl N,fun _ => false,fun i j => ?_⟩
  simp [Matrix.one_apply,sign]

theorem neg_signed {A : Matrix N N ℂ} (h : SignedPermutation A) :
    SignedPermutation (-A) := by
  obtain ⟨p,s,hs⟩ := h
  refine ⟨p,fun i => !s i,fun i j => ?_⟩
  change -(A i j) = if p i = j then sign (!s i) else 0
  rw [hs i j]
  by_cases h : p i = j <;> simp [h,sign_not]

theorem mul_signed {A B : Matrix N N ℂ} (hA : SignedPermutation A)
    (hB : SignedPermutation B) : SignedPermutation (A * B) := by
  obtain ⟨p,s,hs⟩ := hA
  obtain ⟨q,t,ht⟩ := hB
  refine ⟨p.trans q,fun i => s i ^^ t (p i),fun i j => ?_⟩
  rw [Matrix.mul_apply]
  simp only [hs,ht,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Equiv.trans_apply,sign_xor]
  by_cases h : q (p i) = j <;> simp [h]

theorem kronecker_signed {A : Matrix N N ℂ} {B : Matrix M M ℂ}
    (hA : SignedPermutation A) (hB : SignedPermutation B) : SignedPermutation (A ⊗ₖ B) := by
  obtain ⟨p,s,hs⟩ := hA
  obtain ⟨q,t,ht⟩ := hB
  refine ⟨p.prodCongr q,fun z => s z.1 ^^ t z.2,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kronecker_apply,hs,ht,Equiv.prodCongr_apply,sign_xor]
  by_cases h : p i = k <;> by_cases h' : q j = l <;> simp [h,h']

theorem reindex_signed {N' : Type} [Fintype N'] (e : N ≃ N') {A : Matrix N N ℂ}
    (h : SignedPermutation A) : SignedPermutation (A.submatrix e.symm e.symm) := by
  obtain ⟨p,s,hs⟩ := h
  refine ⟨(e.symm.trans p).trans e,fun i => s (e.symm i),fun i j => ?_⟩
  simp only [Matrix.submatrix_apply,hs,Equiv.trans_apply]
  have hiff : e (p (e.symm i)) = j ↔ p (e.symm i) = e.symm j := (e.eq_symm_apply).symm
  change (if p (e.symm i) = e.symm j then sign (s (e.symm i)) else 0) =
    if ((e.symm.trans p).trans e) i = j then sign (s (e.symm i)) else 0
  by_cases h : p (e.symm i) = e.symm j
  · have h' : ((e.symm.trans p).trans e) i = j := hiff.mpr h
    rw [ite_eq_left h,ite_eq_left h']
  · have h' : ((e.symm.trans p).trans e) i ≠ j := fun he => h (hiff.mp he)
    rw [ite_eq_right h,ite_eq_right h']

theorem permMatrix_signed (p : Equiv.Perm N) : SignedPermutation (p.permMatrix ℂ) := by
  refine ⟨p,fun _ => false,fun i j => ?_⟩
  simp [Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,sign]

theorem diagonal_signed (s : N → Bool) : SignedPermutation (Matrix.diagonal (fun i => sign (s i))) := by
  refine ⟨Equiv.refl N,s,fun i j => ?_⟩
  by_cases h : i = j <;> simp [h]

theorem product_signed {I : Type} (l : List I) (A : I → Matrix N N ℂ)
    (hA : ∀ i, SignedPermutation (A i)) : SignedPermutation ((l.map A).prod) := by
  induction l with
  | nil => exact one_signed
  | cons i l ih => exact mul_signed (hA i) ih

/-- All tensor coordinates remain signed permutations. The product of
their signs is itself ±1; the underlying map acts coordinatewise. -/
theorem tensor_signed {I : Type} [Fintype I] (A : I → Matrix N N ℂ)
    (hA : ∀ i, SignedPermutation (A i)) :
    SignedPermutation (Matrix.of fun x y : I → N => ∏ i, A i (x i) (y i)) := by
  choose p s hs using hA
  let P : Equiv.Perm (I → N) := Equiv.piCongrRight p
  have hsign (x : I → N) (S : Finset I) : ∃ b : Bool, ∏ i ∈ S, sign (s i (x i)) = sign b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨false,by simp [sign]⟩
    | @insert i S hi ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨s i (x i) ^^ b,by rw [Finset.prod_insert hi,hb,sign_xor]⟩
  choose b hb using fun x => hsign x Finset.univ
  refine ⟨P,b,fun x y => ?_⟩
  simp only [Matrix.of_apply]
  simp only [hs,Fintype.prod_ite_zero]
  by_cases he : P x = y
  · have hh : ∀ i, p i (x i) = y i := congrFun he
    simp [he,hh,hb]
  · have hh : ¬ ∀ i, p i (x i) = y i := fun h => he (funext h)
    simp [he,hh]


end HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation

#print axioms HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation.mul_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation.kronecker_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation.product_signed

#print axioms HaltingLCS.NativeRevisionConsequencesTraceSignedPermutation.tensor_signed
