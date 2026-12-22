module

public import Papers.LowTotalDegree.RevisedTensor.AbsCommutator
import Mathlib.Tactic

/-! Repeat the check isometry on each block row or column. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N A I J : Type*} [Fintype N] [Fintype A] [Fintype I] [Fintype J]

/-- The isometry acts as identity on the preexisting block index. -/
def krausRepeat [DecidableEq I] (K : A → Matrix N N ℂ) :
    Matrix (I × (A × N)) (I × N) ℂ :=
  of fun i j => if i.1 = j.1 then K i.2.1 i.2.2 j.2 else 0

omit [Fintype J] in
theorem krausRepeat_complete [DecidableEq I] [DecidableEq N]
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hK1 : ∑ a, K a * K a = 1) :
    (krausRepeat (I := I) K)ᴴ * krausRepeat (I := I) K = 1 := by
  ext ⟨i, m⟩ ⟨j, n⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausRepeat, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases e : i = j
  · subst j
    have he (k : I) : (∑ a, ∑ b,
        star (if k = i then K a b m else 0) * (if k = i then K a b n else 0)) =
        if k = i then (∑ a, K a * K a) m n else 0 := by
      by_cases h : k = i
      · simp only [h, ite_true, Matrix.sum_apply, Matrix.mul_apply]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
          rw [← Matrix.conjTranspose_apply, (hK a).eq]
      · simp [h]
    simp only [he, hK1, sum_ite_eq', mem_univ, ite_true, true_and, Matrix.one_apply]
  · simp [e, Ne.symm e]

/-- The output projection onto one answer, repeated on the block index. -/
def krausRepeatProj [DecidableEq I] [DecidableEq A] [DecidableEq N] (a : A) :
    Matrix (I × (A × N)) (I × (A × N)) ℂ :=
  diagonal fun j => if j.2.1 = a then 1 else 0

omit [Fintype N] [Fintype A] [Fintype I] [Fintype J] in
theorem krausRepeatProj_adjoint [DecidableEq I] [DecidableEq A] [DecidableEq N] (a : A) :
    (krausRepeatProj (N := N) (I := I) a).IsHermitian := by
  unfold krausRepeatProj Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  split <;> simp_all

omit [Fintype A] in
/-- Entries of a lifted rectangular block matrix are the entries of the
opposite or matching Kraus slice of its individual blocks. -/
theorem krausRepeat_slice [DecidableEq I] [DecidableEq J]
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (G : Matrix (I × N) (J × N) ℂ) (i : I) (j : J) (a b : A) (m n : N) :
    (krausRepeat (I := I) K * G * (krausRepeat (I := J) K)ᴴ) (i, a, m) (j, b, n) =
      (K a * (G.submatrix (fun k => (i, k)) (fun k => (j, k))) * K b) m n := by
  have hl (v : J × N) : (krausRepeat (I := I) K * G) (i, a, m) v =
      ∑ k, K a m k * G (i, k) v := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, krausRepeat, Matrix.of_apply]
    calc
      _ = ∑ z : I, if i = z then ∑ k, K a m k * G (z, k) v else 0 := by
        refine sum_congr rfl fun z _ => ?_
        split <;> simp_all
      _ = _ := by simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply]
  change (∑ z : J, ∑ k : N,
      (∑ y : I, ∑ l : N, krausRepeat K (i, a, m) (y, l) * G (y, l) (z, k)) *
        star (krausRepeat K (j, b, n) (z, k))) = _
  have he (z : J) (k : N) :
      star (krausRepeat K (j, b, n) (z, k)) = if j = z then K b k n else 0 := by
    simp only [krausRepeat, Matrix.of_apply]
    split
    · rw [← Matrix.conjTranspose_apply, (hK b).eq]
    · simp
  have hinner (z : J) (k : N) :
      (∑ y : I, ∑ l : N, krausRepeat K (i, a, m) (y, l) * G (y, l) (z, k)) =
        ∑ l : N, K a m l * G (i, l) (z, k) := by
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type] using hl (z, k)
  simp only [he, hinner]
  have houter (z : J) :
      (∑ k : N, (∑ l : N, K a m l * G (i, l) (z, k)) *
        (if j = z then K b k n else 0)) =
        if j = z then ∑ k : N, (∑ l : N, K a m l * G (i, l) (z, k)) * K b k n else 0 := by
    split <;> simp_all
  rw [show (∑ z : J, ∑ k : N, (∑ l : N, K a m l * G (i, l) (z, k)) *
      (if j = z then K b k n else 0)) = _ from sum_congr rfl fun z _ => houter z]
  simp


omit [Fintype I] [Fintype J] [Fintype N] in
theorem answer_mask_commutator_count [DecidableEq A] (a b : A) (z : ℂ) :
    (∑ t : A, Complex.normSq
      ((if a = t then 1 else 0) * z - z * (if b = t then 1 else 0))) =
        if a = b then 0 else 2 * Complex.normSq z := by
  by_cases hab : a = b
  · subst b
    simp
  · have he (t : A) : Complex.normSq
        ((if a = t then 1 else 0) * z - z * (if b = t then 1 else 0)) =
          (if a = t then Complex.normSq z else 0) +
            (if b = t then Complex.normSq z else 0) := by
      by_cases ha : a = t
      · have hb : b ≠ t := fun hb => hab (ha.trans hb.symm)
        simp [ha, hb]
      · by_cases hb : b = t <;> simp [ha, hb]
    simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hab, ite_false, two_mul]

/-- Count the two ways each off-diagonal lifted block enters a projection commutator. -/
theorem krausRepeat_commutator_count [DecidableEq I] [DecidableEq J] [DecidableEq A]
    [DecidableEq N] (Y : Matrix (I × (A × N)) (J × (A × N)) ℂ) :
    (∑ t, rectSquare (krausRepeatProj t * Y - Y * krausRepeatProj t)) =
      2 * ∑ j : J × (A × N), ∑ i : I × (A × N),
        if i.2.1 = j.2.1 then 0 else Complex.normSq (Y i j) := by
  simp only [rectSquare_entries, Matrix.sub_apply, krausRepeatProj, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [answer_mask_commutator_count]
  split <;> simp_all


/-- Identify the lifted off-diagonal mass with the sum of defects of the
blocks, before averaging over queries. -/
theorem krausRepeat_offdiag [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (G : Matrix (I × N) (J × N) ℂ) :
    let Y := krausRepeat (I := I) K * G * (krausRepeat (I := J) K)ᴴ
    (∑ j : J × (A × N), ∑ i : I × (A × N),
        if i.2.1 = j.2.1 then 0 else Complex.normSq (Y i j)) =
      ∑ i : I, ∑ j : J, ∑ a : A, ∑ b ∈ univ.erase a,
        rectSquare (K a * G.submatrix (fun k => (i, k)) (fun k => (j, k)) * K b) := by
  classical
  let T := (J × (A × N)) × (I × (A × N))
  let S := I × (J × (A × (A × (N × N))))
  let e : T ≃ S :=
    { toFun := fun z => (z.2.1, z.1.1, z.2.2.1, z.1.2.1, z.1.2.2, z.2.2.2)
      invFun := fun z => ((z.2.1, z.2.2.2.1, z.2.2.2.2.1), (z.1, z.2.2.1, z.2.2.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let V (z : S) := K z.2.2.1 *
    G.submatrix (fun k => (z.1, k)) (fun k => (z.2.1, k)) * K z.2.2.2.1
  let Y := krausRepeat (I := I) K * G * (krausRepeat (I := J) K)ᴴ
  change (∑ j : J × (A × N), ∑ i : I × (A × N),
    if i.2.1 = j.2.1 then 0 else Complex.normSq (Y i j)) = _
  calc
    _ = ∑ z : T, if z.2.2.1 = z.1.2.1 then 0 else Complex.normSq (Y z.2 z.1) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ z : S, if z.2.2.1 = z.2.2.2.1 then 0 else
          Complex.normSq (V z z.2.2.2.2.2 z.2.2.2.2.1) := by
      apply Fintype.sum_equiv e
      intro z
      change (if z.2.2.1 = z.1.2.1 then 0 else Complex.normSq (Y z.2 z.1)) =
        if z.2.2.1 = z.1.2.1 then 0 else Complex.normSq
          ((K z.2.2.1 * G.submatrix (fun k => (z.2.1, k)) (fun k => (z.1.1, k)) *
            K z.1.2.1) z.2.2.2 z.1.2.2)
      rcases z with ⟨⟨j, b, n⟩, ⟨i, a, m⟩⟩
      dsimp only [Y]
      rw [krausRepeat_slice K hK]
    _ = _ := by
      dsimp only [V, S]
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
      rw [show univ.erase a = (univ : Finset A).filter (a ≠ ·) by
        ext b
        simp [Finset.mem_erase, ne_comm], Finset.sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hab : a = b <;> simp [hab, rectSquare_entries]


noncomputable def krausOff [DecidableEq A] (K : A → Matrix N N ℂ)
    (S : Matrix (I × N) (J × N) ℂ) : ℝ :=
  ∑ i : I, ∑ j : J, ∑ a : A, ∑ b ∈ univ.erase a,
    rectSquare (K a * S.submatrix (fun k => (i, k)) (fun k => (j, k)) * K b)

open scoped Classical in
theorem blockDefect_as_offAvg {Q : Type*} [Fintype Q] (p : Q → ℝ) (hp1 : ∑ x, p x = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hKsq : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (S : Matrix (I × N) (J × N) ℂ) :
    (∑ i : I, ∑ j : J, blockDefect p M
      (S.submatrix (fun k => (i, k)) (fun k => (j, k)))) = ∑ x, p x * krausOff (K x) S := by
  simp only [blockDefect_off_diagonal p hp1 M K hK hKsq hM, krausOff, Finset.mul_sum,
    rectSquare, hsSquare]
  calc
    _ = ∑ i : I, ∑ x : Q, ∑ j : J, ∑ a : A, ∑ b ∈ univ.erase a,
        p x * (((K x a * S.submatrix (fun k => (i, k)) (fun k => (j, k)) * K x b)ᴴ) *
          (K x a * S.submatrix (fun k => (i, k)) (fun k => (j, k)) * K x b)).trace.re :=
      sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 850000 in
-- The proof changes from six nested indices to the two lifted full-matrix indices.
open scoped Classical in
/-- M11's block defect inequality for the modulus of any rectangular list. -/
theorem block_modulus_defect
    {Q : Type*} [Fintype Q] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hKsq : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (G : Matrix (I × N) (J × N) ℂ) :
    (∑ i : J, ∑ j : J, blockDefect p M
      ((CFC.sqrt (Gᴴ * G)).submatrix (fun k => (i, k)) (fun k => (j, k)))) ≤
      2 * ∑ i : I, ∑ j : J, blockDefect p M
        (G.submatrix (fun k => (i, k)) (fun k => (j, k))) := by
  classical
  have hloc (x : Q) : krausOff (K x) (CFC.sqrt (Gᴴ * G)) ≤ 2 * krausOff (K x) G := by
    let U := krausRepeat (I := I) (K x)
    let V := krausRepeat (I := J) (K x)
    let Y := U * G * Vᴴ
    have hc : ∑ a, K x a * K x a = 1 := by simp only [hKsq, hM]
    have hu := krausRepeat_complete (I := I) (K x) (hK x) hc
    have hv := krausRepeat_complete (I := J) (K x) (hK x) hc
    have he : CFC.sqrt (Yᴴ * Y) = V * CFC.sqrt (Gᴴ * G) * Vᴴ :=
      rectangular_modulus_lift G U V
        (by
          convert hu using 1
          ext i j
          simp only [Matrix.one_apply]
          split <;> simp_all) (by
          convert hv using 1
          ext i j
          simp only [Matrix.one_apply]
          split <;> simp_all)
    have h (a : A) := rectangular_modulus_commutator Y
      (krausRepeatProj (N := N) (I := I) a) (krausRepeatProj (N := N) (I := J) a)
      (krausRepeatProj_adjoint _) (krausRepeatProj_adjoint _)
    have hsum := sum_le_sum (s := (univ : Finset A)) fun a _ => h a
    rw [← Finset.mul_sum, krausRepeat_commutator_count, krausRepeat_commutator_count, he,
      krausRepeat_offdiag (K x) (hK x), krausRepeat_offdiag (K x) (hK x)] at hsum
    change 2 * krausOff (K x) (CFC.sqrt (Gᴴ * G)) ≤ 2 * (2 * krausOff (K x) G) at hsum
    linarith only [hsum]
  calc
    _ = ∑ x, p x * krausOff (K x) (CFC.sqrt (Gᴴ * G)) :=
      blockDefect_as_offAvg p hp1 M K hK hKsq hM (CFC.sqrt (Gᴴ * G))
    _ ≤ 2 * ∑ x, p x * krausOff (K x) G := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      simpa only [mul_left_comm (2 : ℝ) (p x)] using mul_le_mul_of_nonneg_left (hloc x) (hp x)
    _ = _ := congrArg (2 * ·) (blockDefect_as_offAvg p hp1 M K hK hKsq hM G).symm

end Papers.LowTotalDegree.RevisedTensor
