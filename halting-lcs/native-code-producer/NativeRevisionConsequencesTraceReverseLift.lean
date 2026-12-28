import NativeRevisionConsequencesTracePermutationFamily
import NativeRevisionConsequencesTraceCore

/-! Reverse the two-sheet signed permutation lift. A permutation family
commuting with a central fixed-point-free involution acts by signed
permutations on one representative from every marker pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeRevisionConsequencesTraceReverseLift
open Classical Matrix
open NativeRevisionConsequencesTraceSignedPermutation
open NativeRevisionConsequencesTracePermutationLift
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {N : Type} [Fintype N]

def isRep (J : Equiv.Perm N) (x : N) : Prop :=
  Fintype.equivFin N x < Fintype.equivFin N (J x)

abbrev Reps (J : Equiv.Perm N) := {x : N // isRep J x}

theorem rep_rev (J : Equiv.Perm N) (hJ : J * J = 1) (hf : ∀ x, J x ≠ x) (x : N) :
    isRep J (J x) ↔ ¬ isRep J x := by
  have hj : J (J x) = x := congrArg (fun p : Equiv.Perm N => p x) hJ
  have hn : Fintype.equivFin N x ≠ Fintype.equivFin N (J x) :=
    fun h => hf x ((Fintype.equivFin N).injective h).symm
  unfold isRep
  rw [hj]
  constructor
  · exact fun h => not_lt_of_ge h.le
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)

def pairEquiv (J : Equiv.Perm N) (hJ : J * J = 1) (hf : ∀ x, J x ≠ x) :
    Reps J × Bool ≃ N where
  toFun x := if x.2 then J x.1.val else x.1.val
  invFun x := if h : isRep J x then (⟨x,h⟩,false)
    else (⟨J x,(rep_rev J hJ hf x).mpr h⟩,true)
  left_inv x := by
    rcases x with ⟨r,b⟩
    have hj : J (J r.val) = r.val := congrArg (fun p : Equiv.Perm N => p r.val) hJ
    have hn : ¬ isRep J (J r.val) := by
      rw [rep_rev J hJ hf]
      simpa using r.property
    cases b <;> simp [r.property,hn,hj]
  right_inv x := by
    have hj : J (J x) = x := congrArg (fun p : Equiv.Perm N => p x) hJ
    by_cases h : isRep J x <;> simp [h,hj]

theorem pairEquiv_flip (J : Equiv.Perm N) (hJ : J * J = 1) (hf : ∀ x, J x ≠ x)
    (x : Reps J × Bool) :
    pairEquiv J hJ hf (x.1,!x.2) = J (pairEquiv J hJ hf x) := by
  rcases x with ⟨r,b⟩
  have hj : J (J r.val) = r.val := congrArg (fun p : Equiv.Perm N => p r.val) hJ
  cases b <;> simp [pairEquiv,hj]

def conjPerm {R X : Type} (e : R ≃ X) (p : Equiv.Perm X) : Equiv.Perm R :=
  (e.trans p).trans e.symm

theorem conj_mul {R X : Type} (e : R ≃ X) (p q : Equiv.Perm X) :
    conjPerm e (p * q) = conjPerm e p * conjPerm e q := by
  ext x
  simp [conjPerm,Equiv.Perm.mul_apply]

theorem conj_one {R X : Type} (e : R ≃ X) : conjPerm e 1 = 1 := by
  ext x
  simp [conjPerm]

theorem flip_apply {R : Type} (x : R × Bool) :
    (SignedData.minusOne R).lift x = (x.1,!x.2) := by
  rcases x with ⟨i,b⟩
  cases b <;> rfl

theorem conj_marker (J : Equiv.Perm N) (hJ : J * J = 1) (hf : ∀ x, J x ≠ x) :
    conjPerm (pairEquiv J hJ hf) J = (SignedData.minusOne (Reps J)).lift := by
  apply Equiv.ext
  intro x
  rw [flip_apply,conjPerm]
  change (pairEquiv J hJ hf).symm (J (pairEquiv J hJ hf x)) = _
  rw [← pairEquiv_flip J hJ hf x,Equiv.symm_apply_apply]

variable {R : Type} [Fintype R]

theorem lift_injective : Function.Injective (SignedData.lift (N := R)) := by
  intro a b h
  have hf : a.forward = b.forward := by
    have hh := congrArg Equiv.symm h
    simpa [SignedData.lift] using hh
  have hp (i : R) : a.p i = b.p i := congrArg Prod.fst (congrArg (fun p : Equiv.Perm (R × Bool) => p (i,false)) hf)
  have hs (i : R) : a.s i = b.s i := by
    have hh := congrArg Prod.snd (congrArg (fun p : Equiv.Perm (R × Bool) => p (i,false)) hf)
    simpa [SignedData.forward] using hh
  cases a; cases b
  congr
  · exact Equiv.ext hp
  · exact funext hs

private theorem perm_pair (p : Equiv.Perm (R × Bool))
    (h : Commute p (SignedData.minusOne R).lift) (i : R) (b : Bool) :
    p (i,b) = ((p (i,false)).1,b ^^ (p (i,false)).2) := by
  cases b
  · simp
  · have hh := congrArg (fun q : Equiv.Perm (R × Bool) => q (i,false)) h.eq
    simp only [Equiv.Perm.mul_apply,flip_apply,Bool.not_false] at hh
    simpa only [Bool.true_xor] using hh

def basePerm (p : Equiv.Perm (R × Bool))
    (h : Commute p (SignedData.minusOne R).lift) : Equiv.Perm R where
  toFun i := (p⁻¹ (i,false)).1
  invFun i := (p (i,false)).1
  left_inv i := by
    have hh := congrArg Prod.fst (p.apply_symm_apply (i,false))
    change (p (p⁻¹ (i,false))).1 = i at hh
    rw [show p⁻¹ (i,false) = ((p⁻¹ (i,false)).1,(p⁻¹ (i,false)).2) from rfl,
      perm_pair p h] at hh
    exact hh
  right_inv i := by
    have hh := congrArg Prod.fst (p.symm_apply_apply (i,false))
    change (p⁻¹ (p (i,false))).1 = i at hh
    rw [show p (i,false) = ((p (i,false)).1,(p (i,false)).2) from rfl,
      perm_pair p⁻¹ h.inv_left] at hh
    exact hh

def backwardData (p : Equiv.Perm (R × Bool))
    (h : Commute p (SignedData.minusOne R).lift) : SignedData R :=
  ⟨basePerm p h,fun i => (p⁻¹ (i,false)).2⟩

theorem backwardData_lift (p : Equiv.Perm (R × Bool))
    (h : Commute p (SignedData.minusOne R).lift) : (backwardData p h).lift = p := by
  have he : (backwardData p h).forward = p.symm := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    exact (perm_pair p⁻¹ h.inv_left i b).symm
  change (backwardData p h).forward.symm = p
  rw [he,Equiv.symm_symm]

theorem data_signed (a : SignedData R) : SignedPermutation a.matrix :=
  ⟨a.p,a.s,fun _ _ => rfl⟩

theorem data_contraction [Nonempty R] (a : SignedData R) : ‖a.matrix‖ ≤ 1 := by
  have he : a.matrix = Matrix.diagonal (fun i => sign (a.s i)) * a.p.permMatrix ℂ := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases h : a.p i = j <;> simp [SignedData.matrix,Equiv.Perm.permMatrix,
      PEquiv.toMatrix,Equiv.toPEquiv_apply,h]
  rw [he]
  have hd : ‖Matrix.diagonal (fun i => sign (a.s i))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply pi_norm_le_iff_of_nonneg zero_le_one |>.mpr
    intro i
    cases a.s i <;> simp [sign]
  calc
    _ ≤ ‖Matrix.diagonal (fun i => sign (a.s i))‖ * ‖a.p.permMatrix ℂ‖ := norm_mul_le _ _
    _ ≤ 1 * ‖a.p.permMatrix ℂ‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ 1 := by simpa using Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) a.p

/-- Reverse the exact row law under the faithful signed representation. -/
theorem reverse_row (a b c : SignedData R) (z : Bool)
    (h : a.lift * b.lift * c.lift = if z then (SignedData.minusOne R).lift else 1) :
    a.matrix * b.matrix * c.matrix = if z then -(1 : Matrix R R ℂ) else 1 := by
  cases z
  · have he : (a.mul b).mul c = SignedData.one R := by
      apply lift_injective
      rw [lift_mul,lift_mul,lift_one]
      simpa using h
    simpa [matrix_mul,matrix_one] using congrArg SignedData.matrix he
  · have he : (a.mul b).mul c = SignedData.minusOne R := by
      apply lift_injective
      rw [lift_mul,lift_mul]
      simpa using h
    simpa [matrix_mul,matrix_minusOne] using congrArg SignedData.matrix he

/-- A finite fixed-point-free marked permutation solution gives a genuine
contraction assignment with exactly the prescribed signed triple products.
Only row products and centrality of J are needed for this implication. -/
theorem reverse_family {V I : Type} [Nonempty N] (P : V → Equiv.Perm N)
    (J : Equiv.Perm N) (hJ : J*J=1) (hf : ∀ x, J x ≠ x)
    (hC : ∀ v, Commute (P v) J)
    (row : I → Fin 3 → V) (rhs : I → Bool)
    (hProd : ∀ i, P (row i 0) * P (row i 1) * P (row i 2) = if rhs i then J else 1) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : V → Matrix R R ℂ),
      (∀ v, SignedPermutation (A v)) ∧ (∀ v, ‖A v‖ ≤ 1) ∧
      ∀ i, A (row i 0) * A (row i 1) * A (row i 2) =
        if rhs i then -(1 : Matrix R R ℂ) else 1 := by
  let e := pairEquiv J hJ hf
  let R := Reps J
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Nonempty R := ⟨(e.symm (Classical.choice (inferInstance : Nonempty N))).1⟩
  let p (v : V) := conjPerm e (P v)
  have hj : conjPerm e J = (SignedData.minusOne R).lift := conj_marker J hJ hf
  have hc (v : V) : Commute (p v) (SignedData.minusOne R).lift := by
    change p v * (SignedData.minusOne R).lift = (SignedData.minusOne R).lift * p v
    rw [← hj,← conj_mul,← conj_mul,(hC v).eq]
  let a (v : V) := backwardData (p v) (hc v)
  refine ⟨R,inferInstance,inferInstance,fun v => (a v).matrix,
    fun v => data_signed _,fun v => data_contraction _,?_⟩
  intro i
  apply reverse_row
  simp only [a,backwardData_lift,p,← conj_mul]
  rw [hProd i]
  cases rhs i <;> simp [hj,conj_one]
  rfl

end
end HaltingLCS.NativeRevisionConsequencesTraceReverseLift
#print axioms HaltingLCS.NativeRevisionConsequencesTraceReverseLift.reverse_family
