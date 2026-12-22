module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Finite maximal-family argument for the actual matrix bad corners
in ALT Theorem 2.4. One family for the union of both bad predicates is
enough: its complement excludes both types. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMaximalBadFamily

open Matrix Finset ALTProjectionThreshold ALTHermitianCoarea BaseSchmidtMismatch
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev M (n : Type) := Matrix n n ℂ

def Proj (P : M n) : Prop := Pᴴ = P ∧ P * P = P

structure Family {m : ℕ} (Bad : M n → Prop) (p : Fin m → M n) : Prop where
  proj : ∀ i, Proj (p i)
  ne_zero : ∀ i, p i ≠ 0
  bad : ∀ i, Bad (p i)
  orthogonal : ∀ i j, i ≠ j → p i * p j = 0

omit [DecidableEq n] in
theorem trace_ge_one {P : M n} (hP : Proj P) (h0 : P ≠ 0) :
    1 ≤ (Matrix.trace P).re := by
  classical
  have hH : P.IsHermitian := hP.1
  let v := hH.eigenvalues
  let F := basis hH.eigenvectorUnitary
  have he : P = F (weight v) := hH.spectral_theorem
  have hEig : weight v * weight v = weight v := by
    apply F.injective
    change F (weight v * weight v) = F (weight v)
    calc
      _ = F (weight v) * F (weight v) := F.map_mul _ _
      _ = _ := by rw [← he, hP.2]
  have hVal (i : n) : v i = 0 ∨ v i = 1 := by
    have hh := congrArg (fun Q : M n => (Q i i).re) hEig
    simp only [weight, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    have hz : v i * (v i - 1) = 0 := by nlinarith only [hh]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  have hx : ∃ i, v i = 1 := by
    by_contra! hnot
    have hz : v = 0 := funext fun i => (hVal i).resolve_right (hnot i)
    apply h0
    rw [he, hz]
    simp only [weight, Pi.zero_apply, Complex.ofReal_zero, Matrix.diagonal_zero, map_zero]
  obtain ⟨i, hi⟩ := hx
  have hSum : (Matrix.trace P).re = ∑ j, v j := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [v]
  rw [hSum, ← hi]
  exact Finset.single_le_sum (fun j _ => (hVal j).elim (fun h => by rw [h])
      (fun h => by rw [h]; norm_num)) (Finset.mem_univ i)

omit [DecidableEq n] in
theorem family_sum_mul {m : ℕ} {Bad : M n → Prop} {p : Fin m → M n}
    (hp : Family Bad p) (j : Fin m) :
    (∑ i, p i) * p j = p j := by
  rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact (hp.proj j).2
  · intro i _ hij
    exact hp.orthogonal i j hij

omit [DecidableEq n] in
theorem family_sum_proj {m : ℕ} {Bad : M n → Prop} {p : Fin m → M n}
    (hp : Family Bad p) : Proj (∑ j, p j) := by
  constructor
  · simp only [Matrix.conjTranspose_sum, fun j => (hp.proj j).1]
  · rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => family_sum_mul hp j

omit [DecidableEq n] in
theorem family_size {m : ℕ} {Bad : M n → Prop} {p : Fin m → M n}
    (hp : Family Bad p) : m ≤ Fintype.card n := by
  classical
  let S := ∑ j, p j
  have hS := family_sum_proj hp
  have hC := complement_projection S hS.1 hS.2
  have htr := (Complex.nonneg_iff.mp (projection_pos (1 - S) hC.1 hC.2).trace_nonneg).1
  simp only [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Complex.natCast_re] at htr
  have hsmall : (Matrix.trace S).re ≤ Fintype.card n := sub_nonneg.mp htr
  have hlarge : (m : ℝ) ≤ (Matrix.trace S).re := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      trace_ge_one (hp.proj i) (hp.ne_zero i))
    simpa [S, Matrix.trace_sum, Complex.re_sum] using hh
  exact_mod_cast hlarge.trans hsmall

theorem extend {m : ℕ} {Bad : M n → Prop} {p : Fin m → M n} (hp : Family Bad p)
    (P : M n) (hP : Proj P) (h0 : P ≠ 0) (hB : Bad P) (hC : P * (1 - ∑ j, p j) = P) :
    Family Bad (Fin.cons P p) := by
  have hPS : P * (∑ j, p j) = 0 := by
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_self] at hC
  have hPi (i : Fin m) : P * p i = 0 := by
    calc
      _ = P * ((∑ j, p j) * p i) := by rw [family_sum_mul hp]
      _ = _ := by rw [← Matrix.mul_assoc, hPS, Matrix.zero_mul]
  have hiP (i : Fin m) : p i * P = 0 := by
    have hh := congrArg Matrix.conjTranspose (hPi i)
    simpa only [Matrix.conjTranspose_mul, (hp.proj i).1, hP.1, Matrix.conjTranspose_zero] using hh
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hP
    · simpa only [Fin.cons_succ] using hp.proj j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using h0
    · simpa only [Fin.cons_succ] using hp.ne_zero j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hB
    · simpa only [Fin.cons_succ] using hp.bad j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
      <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact False.elim (h rfl)
    · intro _
      simpa only [Fin.cons_zero, Fin.cons_succ] using hPi j
    · intro _
      simpa only [Fin.cons_succ, Fin.cons_zero] using hiP i
    · intro h
      simpa only [Fin.cons_succ] using hp.orthogonal i j (fun he => h (congrArg Fin.succ he))

/-- A largest family of nonzero bad projections exists and its
orthogonal complement contains no nonzero bad projection. -/
theorem exists_maximal_family (Bad : M n → Prop) :
    ∃ (m : ℕ) (p : Fin m → M n), Family Bad p ∧
      ∀ (P : M n), Proj P → P ≠ 0 → P * (1 - ∑ j, p j) = P → ¬ Bad P := by
  classical
  let W (m : ℕ) : Prop := ∃ p : Fin m → M n, Family Bad p
  let m := Nat.findGreatest W (Fintype.card n)
  have hz : W 0 :=
    ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (P := W) (Nat.zero_le (Fintype.card n)) hz
  refine ⟨m, p, hp, fun P hP h0 hC hB => ?_⟩
  have hExt := extend hp P hP h0 hB hC
  have hbad : m + 1 ≤ m :=
    Nat.le_findGreatest (P := W) (family_size hExt) ⟨Fin.cons P p, hExt⟩
  omega

end Papers.LowTotalDegree.BCSHalting.ALTMaximalBadFamily
