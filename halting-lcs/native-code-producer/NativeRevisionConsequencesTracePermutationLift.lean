import NativeRevisionConsequencesTraceSignedPermutation

/-! Signed permutation matrices act faithfully on the two signed copies of
the basis. The lift makes -I a fixed-point-free involution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTracePermutationLift
open Classical Matrix
open NativeRevisionConsequencesTraceSignedPermutation
variable {N : Type} [Fintype N]

structure SignedData (N : Type) where
  p : Equiv.Perm N
  s : N → Bool

noncomputable def SignedData.matrix (a : SignedData N) : Matrix N N ℂ :=
  Matrix.of fun i j => if a.p i = j then sign (a.s i) else 0

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at h <;> rfl

theorem matrix_injective : Function.Injective (SignedData.matrix (N := N)) := by
  intro a b h
  have hp (i : N) : a.p i = b.p i := by
    have he := congrFun (congrFun h i) (a.p i)
    simp only [SignedData.matrix, Matrix.of_apply, ite_true] at he
    by_contra hn
    have hn' : b.p i ≠ a.p i := Ne.symm hn
    rw [ite_eq_right hn'] at he
    exact sign_ne_zero _ he
  have hs (i : N) : a.s i = b.s i := by
    have he := congrFun (congrFun h i) (a.p i)
    simp only [SignedData.matrix, Matrix.of_apply, ite_true, hp i] at he
    exact sign_injective he
  cases a; cases b
  congr
  · exact Equiv.ext hp
  · exact funext hs

def SignedData.mul (a b : SignedData N) : SignedData N :=
  ⟨a.p.trans b.p,fun i => a.s i ^^ b.s (a.p i)⟩

theorem matrix_mul (a b : SignedData N) :
    (a.mul b).matrix = a.matrix * b.matrix := by
  ext i j
  simp only [SignedData.mul,SignedData.matrix,Matrix.of_apply,Equiv.trans_apply,
    sign_xor,Matrix.mul_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : b.p (a.p i) = j <;> simp [h]

def SignedData.forward (a : SignedData N) : Equiv.Perm (N × Bool) where
  toFun x := (a.p x.1,x.2 ^^ a.s x.1)
  invFun x := (a.p.symm x.1,x.2 ^^ a.s (a.p.symm x.1))
  left_inv x := by
    rcases x with ⟨i,c⟩
    simp
  right_inv x := by
    rcases x with ⟨i,c⟩
    simp

/-- A matrix acts on column basis vectors by the inverse of its row
permutation; using inverse gives the homomorphic convention. -/
def SignedData.lift (a : SignedData N) : Equiv.Perm (N × Bool) := a.forward.symm

def SignedData.one (N : Type) : SignedData N := ⟨Equiv.refl N,fun _ => false⟩
def SignedData.minusOne (N : Type) : SignedData N := ⟨Equiv.refl N,fun _ => true⟩

theorem matrix_one : (SignedData.one N).matrix = (1 : Matrix N N ℂ) := by
  ext i j
  simp [SignedData.one,SignedData.matrix,Matrix.one_apply,sign]

theorem matrix_minusOne : (SignedData.minusOne N).matrix = -(1 : Matrix N N ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [SignedData.minusOne,SignedData.matrix,sign,h]

theorem lift_mul (a b : SignedData N) : (a.mul b).lift = a.lift * b.lift := by
  apply Equiv.ext
  rintro ⟨i,c⟩
  change (a.p.symm (b.p.symm i), c ^^ (a.s (a.p.symm (b.p.symm i)) ^^
      b.s (a.p (a.p.symm (b.p.symm i))))) =
      (a.p.symm (b.p.symm i), (c ^^ b.s (b.p.symm i)) ^^ a.s (a.p.symm (b.p.symm i)))
  rw [a.p.apply_symm_apply]
  congr 1
  cases c <;> cases a.s (a.p.symm (b.p.symm i)) <;> cases b.s (b.p.symm i) <;> rfl

theorem lift_one : (SignedData.one N).lift = 1 := by
  apply Equiv.ext
  rintro ⟨i,c⟩
  simp [SignedData.one,SignedData.lift,SignedData.forward]

theorem lift_minusOne_fixedPointFree (x : N × Bool) : (SignedData.minusOne N).lift x ≠ x := by
  rcases x with ⟨i,c⟩
  cases c <;> simp [SignedData.minusOne,SignedData.lift,SignedData.forward]

theorem lift_minusOne_involution :
    (SignedData.minusOne N).lift * (SignedData.minusOne N).lift = 1 := by
  rw [← lift_mul,← lift_one]
  have he : (SignedData.minusOne N).mul (SignedData.minusOne N) = SignedData.one N := by
    apply matrix_injective
    rw [matrix_mul,matrix_minusOne,matrix_one,neg_mul_neg,one_mul]
  rw [he]

noncomputable def chooseData {A : Matrix N N ℂ} (h : SignedPermutation A) : SignedData N :=
  ⟨h.choose,h.choose_spec.choose⟩

theorem chooseData_matrix {A : Matrix N N ℂ} (h : SignedPermutation A) :
    (chooseData h).matrix = A := by
  ext i j
  exact (h.choose_spec.choose_spec i j).symm

/-- A triple relation of signed permutation matrices yields an exact
permutation equation with a distinguished fixed-point-free involution. -/
theorem lift_row (a b c : SignedData N) (z : Bool)
    (h : a.matrix * b.matrix * c.matrix = if z then -(1 : Matrix N N ℂ) else 1) :
    a.lift * b.lift * c.lift =
      if z then (SignedData.minusOne N).lift else 1 := by
  rw [← lift_mul,← lift_mul]
  cases z
  · have he : (a.mul b).mul c = SignedData.one N := by
      apply matrix_injective
      rw [matrix_mul,matrix_mul,matrix_one]
      simpa using h
    simp [he,lift_one]
  · have he : (a.mul b).mul c = SignedData.minusOne N := by
      apply matrix_injective
      rw [matrix_mul,matrix_mul,matrix_minusOne]
      simpa using h
    simp [he]

end HaltingLCS.NativeRevisionConsequencesTracePermutationLift
#print axioms HaltingLCS.NativeRevisionConsequencesTracePermutationLift.lift_row
#print axioms HaltingLCS.NativeRevisionConsequencesTracePermutationLift.lift_minusOne_fixedPointFree
