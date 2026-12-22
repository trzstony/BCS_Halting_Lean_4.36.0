module

public import Papers.LowTotalDegree.BCSHalting.ConcreteVerifierPerfect
public import Papers.LowTotalDegree.BCSHalting.RepeatedAffineData
public import Papers.LowTotalDegree.BCSHalting.PerfectRepetition
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Tensor the projective affine marginal identities, preserving both the
exact heterogeneous answer flattening and a finite-dimensional EPR basis. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AffineProjectorTensor

open QuantumParallelRepetition PerfectRepetition VerifierPerfectIncidence
open scoped BigOperators ComplexOrder MatrixOrder

variable {I N : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
  {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

def tensorPOVMDep (P : ∀ i, POVM (A i) N) : POVM (∀ i, A i) (I → N) where
  effect a := tensor (fun i => (P i).effect (a i))
  positive a := tensor_positive _ (fun i => (P i).positive (a i))
  complete := by
    ext x y
    simp only [Matrix.sum_apply, tensor]
    rw [← Fintype.prod_sum (fun i a => (P i).effect a (x i) (y i))]
    have he (i : I) : (∑ a, (P i).effect a (x i) (y i)) = (1 : Matrix N N ℂ) (x i) (y i) := by
      simpa only [Matrix.sum_apply] using congrFun (congrFun (P i).complete (x i)) (y i)
    simp only [he]
    exact congrFun (congrFun (tensor_one (I := I) (N := N)) x) y

theorem tensorPOVMDep_proj (P : ∀ i, POVM (A i) N)
    (hP : ∀ i a, (P i).effect a * (P i).effect a = (P i).effect a) (a : ∀ i, A i) :
    (tensorPOVMDep P).effect a * (tensorPOVMDep P).effect a = (tensorPOVMDep P).effect a := by
  change tensor _ * tensor _ = tensor _
  rw [tensor_mul]
  simp only [hP]

private theorem povm_ext' {T d : Type} [Fintype T] [Fintype d] [DecidableEq d]
    {P Q : POVM T d} (h : ∀ a, P.effect a = Q.effect a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

open Classical in
theorem tensorPOVMDep_push (P : ∀ i, POVM (A i) N) (f : ∀ i, A i → B i) :
    OutcomeRelabel.pushPOVM (tensorPOVMDep P) (fun a i => f i (a i)) =
      tensorPOVMDep (fun i => OutcomeRelabel.pushPOVM (P i) (f i)) := by
  apply povm_ext'
  intro b
  ext x y
  simp only [OutcomeRelabel.pushPOVM, Matrix.sum_apply, tensorPOVMDep, tensor, Finset.sum_filter,
    Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he (i : I) :
      (if f i (a i) = b i then (P i).effect (a i) else 0) (x i) (y i) =
        if f i (a i) = b i then (P i).effect (a i) (x i) (y i) else 0 := by
    split <;> rfl
  simp only [he, Fintype.prod_ite_zero, ← funext_iff]
  split <;> rfl

section Rename

variable {E H d e : Type} [Fintype E] [Fintype H] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

/-- Rename both a finite basis and an outcome alphabet by equivalences. -/
def rename (P : POVM H d) (f : E ≃ H) (g : d ≃ e) : POVM E e where
  effect a := Matrix.reindexRingEquiv ℂ g (P.effect (f a))
  positive a := (P.positive (f a)).submatrix g.symm
  complete := by
    rw [← map_sum]
    have h : ∑ a, P.effect (f a) = ∑ z, P.effect z := Fintype.sum_equiv f _ _ fun _ => rfl
    rw [h, P.complete, map_one]

theorem rename_proj (P : POVM H d) (f : E ≃ H) (g : d ≃ e)
    (h : ∀ z, P.effect z * P.effect z = P.effect z) (a : E) :
    (rename P f g).effect a * (rename P f g).effect a = (rename P f g).effect a := by
  change Matrix.reindexRingEquiv ℂ g _ * Matrix.reindexRingEquiv ℂ g _ =
    Matrix.reindexRingEquiv ℂ g _
  rw [← map_mul, h]

variable {E' H' : Type} [Fintype E'] [Fintype H']

open Classical in
theorem rename_push (P : POVM H d) (f : E ≃ H) (g : d ≃ e) (f' : E' ≃ H')
    (r : E → E') (s : H → H') (h : ∀ a, f' (r a) = s (f a)) :
    OutcomeRelabel.pushPOVM (rename P f g) r = rename (OutcomeRelabel.pushPOVM P s) f' g := by
  apply povm_ext'
  intro b
  simp only [OutcomeRelabel.pushPOVM, rename, Finset.sum_filter, map_sum]
  apply Fintype.sum_equiv f
  intro a
  simp only [← h, f'.injective.eq_iff]
  split <;> simp only [map_zero]

end Rename

variable {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}

open AffineGameReuse RepeatedAffineData ConcreteVerifierPerfect

def outEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Fin 1 → ZMod 2) where
  toFun z i _ := z i
  invFun z i := z i 0
  left_inv _ := rfl
  right_inv z := by
    funext i j
    exact congrArg (z i) (Subsingleton.elim 0 j)

noncomputable def basisEquiv (m n : ℕ) : (Fin n → Fin m) ≃ Fin (m ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The exact affine marginal persists under independent repetition and
accommodates the actual, variable row widths. -/
noncomputable def repeatProjectors {D : Data X Y 1} (P : AffineProjectors D m) (n : ℕ) :
    AffineProjectors (data D n) (m ^ n) where
  left xs := rename (tensorPOVMDep (fun i => P.left (xs i))) (unflatten D xs) (basisEquiv m n)
  right ys := rename (tensorPOVMDep (fun i => P.right (ys i))) (outEquiv n) (basisEquiv m n)
  left_proj xs a := rename_proj _ _ _ (tensorPOVMDep_proj _ fun i => P.left_proj (xs i)) a
  right_proj ys a := rename_proj _ _ _ (tensorPOVMDep_proj _ fun i => P.right_proj (ys i)) a
  marginal xs ys h := by
    have hp (i : Fin n) : 0 < D.weight (xs i) (ys i) := by
      by_contra! hn
      have hz := le_antisymm hn (D.nonnegative (xs i) (ys i))
      change 0 < ∏ j, D.weight (xs j) (ys j) at h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at h
      exact lt_irrefl _ h
    change rename (tensorPOVMDep (fun i => P.right (ys i))) (outEquiv n) (basisEquiv m n) =
      OutcomeRelabel.pushPOVM
        (rename (tensorPOVMDep (fun i => P.left (xs i))) (unflatten D xs) (basisEquiv m n))
        ((data D n).signedAnswer xs ys)
    have hcompat (a : Fin (width D xs) → ZMod 2) :
        outEquiv n ((data D n).signedAnswer xs ys a) =
          fun i => D.signedAnswer (xs i) (ys i) (unflatten D xs a i) := by
      funext i j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      exact signed_eq D xs ys a i
    have he := rename_push (tensorPOVMDep (fun i => P.left (xs i))) (unflatten D xs)
      (basisEquiv m n) (outEquiv n) ((data D n).signedAnswer xs ys)
      (fun a i => D.signedAnswer (xs i) (ys i) (a i)) hcompat
    refine Eq.trans ?_ he.symm
    rw [tensorPOVMDep_push]
    simp only [P.marginal _ _ (hp _)]

end Papers.LowTotalDegree.BCSHalting.AffineProjectorTensor
