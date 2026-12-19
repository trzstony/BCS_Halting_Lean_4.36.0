module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PaperLib.Analysis.Matrix.UnitaryPolar
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Papers.LowTotalDegree.PGM
import Mathlib.Tactic

/-!
# Lemma 6.1: rounding an isometry (`tensor-stability`, revised)

Source: revised `tensor-stability.tex`, Section 6, Lemma `lem:round` and its proof.

Let `M_a = V^* E_a V` be a dilation by an isometry `V` and orthogonal projections `E_a` summing to
`I`. For a state `ρ` there is an isometry `W` into the same enlargement such that the `W^* E_a W`
form a projective measurement and `‖(V − W)√ρ‖²_HS ≤ 2(1 − ∑_a tr(ρ M_a²))`.

We state the Hilbert–Schmidt norm as `tr((V − W) ρ (V − W)^*)`, which is the same quantity.

## Proof outline (as in the source)

* `Z = ∑_a E_a V ρ V^* E_a` commutes with every `E_a`.
* `exists_top_proj`: a projection `Q` of rank `dim` (the input dimension) commuting with every
  `E_a` with `tr(QZ) ≥ tr(PZ)` for every `0 ⪯ P ⪯ I` of trace `dim`. The source takes a top
  eigenspace of `Z` with eigenvectors inside the blocks; we take the spectral projection above the
  `dim`-th eigenvalue `τ` and fill up inside the `τ`-eigenspace block by block.
* `W = W₀ U`, where `W₀ W₀^* = Q`, `W₀^* W₀ = I` and `U` is the unitary polar factor of `W₀^* V`
  (PaperLib's `Matrix.exists_unitary_mul_abs_eq`, which allows singular matrices). Then
  `W^* V = |W₀^* V| ⪰ V^* Q V`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Round

open Matrix Finset Comparison
open scoped MatrixOrder ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- An orthogonal projection. -/
def IsProj (P : Matrix m m ℂ) : Prop := Pᴴ = P ∧ P * P = P

omit [DecidableEq m] in
lemma IsProj.posSemidef {P : Matrix m m ℂ} (hP : IsProj P) : P.PosSemidef := by
  have := posSemidef_conjTranspose_mul_self P
  rwa [hP.1, hP.2] at this

lemma IsProj.one_sub {P : Matrix m m ℂ} (hP : IsProj P) : IsProj (1 - P) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hP.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.2, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]
  abel

lemma IsProj.le_one {P : Matrix m m ℂ} (hP : IsProj P) : P ≤ 1 := by
  rw [← sub_nonneg]; exact hP.one_sub.posSemidef.nonneg

/-- Eigenvalues of a projection are `0` or `1`. -/
lemma IsProj.eigenvalues {P : Matrix m m ℂ} (hP : IsProj P) (hH : P.IsHermitian) (i : m) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  set v := ⇑(hH.eigenvectorBasis i)
  have h1 := hH.mulVec_eigenvectorBasis i
  have h2 : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, hP.2]
  rw [h1, mulVec_smul, h1, smul_smul] at h2
  have hv : v ≠ 0 := by
    intro h0
    have := (hH.eigenvectorBasis.orthonormal).ne_zero i
    exact this ((WithLp.ofLp_eq_zero 2).mp h0)
  have : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) • v = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp this with h | h
  · have : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact absurd h hv

omit [DecidableEq m] in
/-- **Orthonormal columns inside a projection.** If `card k ≤ tr P` there are `card k` orthonormal
vectors in the range of `P`. -/
theorem IsProj.exists_isometry {P : Matrix m m ℂ} (hP : IsProj P) (k : Type*) [Fintype k]
    [DecidableEq k]
    (hk : (Fintype.card k : ℝ) ≤ P.trace.re) :
    ∃ W₀ : Matrix m k ℂ, W₀ᴴ * W₀ = 1 ∧ P * W₀ = W₀ := by
  classical
  have hH : P.IsHermitian := hP.1
  set S := univ.filter (fun i => hH.eigenvalues i = 1)
  have htr : P.trace.re = S.card := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases hP.eigenvalues hH i with h | h <;> simp [h]
  rw [htr] at hk
  have hcard : Fintype.card k ≤ Fintype.card S := by
    rw [Fintype.card_coe]; exact_mod_cast hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  set v : k → EuclideanSpace ℂ m := fun j => hH.eigenvectorBasis (f j)
  refine ⟨of fun i j => v j i, ?_, ?_⟩
  · ext j j'
    have hon := hH.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at hon
    have := hon (f j) (f j')
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Subtype.coe_inj, f.injective.eq_iff] at this
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← this, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [v, Pi.star_apply, RCLike.star_def]
    ring
  · ext i j
    have h1 := hH.mulVec_eigenvectorBasis (f j)
    have hf : hH.eigenvalues (f j) = 1 := (mem_filter.mp (f j).2).2
    rw [hf, one_smul] at h1
    have := congrFun h1 i
    simp only [mulVec, dotProduct] at this
    simpa only [Matrix.mul_apply, of_apply, v] using this

omit [DecidableEq m] in
/-- A projection containing another of the same trace equals it. -/
theorem IsProj.eq_of_le_of_trace {Q R : Matrix m m ℂ} (hQ : IsProj Q) (hR : IsProj R)
    (hQR : Q * R = R) (htr : R.trace = Q.trace) : R = Q := by
  have hRQ : R * Q = R := by
    have := congrArg conjTranspose hQR
    rwa [conjTranspose_mul, hQ.1, hR.1] at this
  have hX : (Q - R)ᴴ * (Q - R) = Q - R := by
    rw [conjTranspose_sub, hQ.1, hR.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.2,
      hR.2, hQR, hRQ]
    abel
  have h0 : ((Q - R)ᴴ * (Q - R)).trace = 0 := by rw [hX, trace_sub, htr, sub_self]
  rw [trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero] at h0
  exact h0.symm

omit [DecidableEq m] in
/-- The trace of a projection is a natural number. -/
lemma IsProj.trace_re_nat {P : Matrix m m ℂ} (hP : IsProj P) : ∃ r : ℕ, P.trace.re = r := by
  classical
  have hH : P.IsHermitian := hP.1
  refine ⟨(univ.filter (fun i => hH.eigenvalues i = 1)).card, ?_⟩
  rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalues hH i with h | h <;> simp [h]

omit [DecidableEq m] in
lemma trace_mul_conjTranspose_self {k : Type*} [Fintype k] [DecidableEq k] {W : Matrix m k ℂ}
    (hW : Wᴴ * W = 1) : (W * Wᴴ).trace = Fintype.card k := by
  rw [trace_mul_comm, hW, trace_one]

omit [DecidableEq m] in
lemma isProj_of_isometry {k : Type*} [Fintype k] [DecidableEq k] {W : Matrix m k ℂ}
    (hW : Wᴴ * W = 1) : IsProj (W * Wᴴ) := by
  refine ⟨by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]

/-! ### Spectral projections of a Hermitian matrix -/

section Spectral

variable {Z : Matrix m m ℂ}

lemma trace_cfc (hZ : Z.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Z).trace.re = ∑ i, f (hZ.eigenvalues i) := by
  rw [hZ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal, Complex.re_sum]
  simp

lemma sum_eigenvalues₀ (hZ : Z.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hZ.eigenvalues i) = ∑ j, g (hZ.eigenvalues₀ j) := by
  simp only [IsHermitian.eigenvalues]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun j => g (hZ.eigenvalues₀ j))

lemma cfc_mul_cfc (f g : ℝ → ℝ) : cfc f Z * cfc g Z = cfc (fun t => f t * g t) Z :=
  (cfc_mul f g Z ((Z.finite_real_spectrum).continuousOn _)
    ((Z.finite_real_spectrum).continuousOn _)).symm

lemma cfc_isProj {g : ℝ → ℝ} (hg : ∀ t, g t * g t = g t) :
    IsProj (cfc g Z) := by
  refine ⟨(PGM.cfc_herm Z g).eq, ?_⟩
  rw [cfc_mul_cfc]
  exact cfc_congr fun t _ => hg t

/-- Counting eigenvalues above the `N`-th one. -/
lemma count_above (hZ : Z.IsHermitian) {N : ℕ} (hN : 1 ≤ N) (hNm : N ≤ Fintype.card m) :
    ∑ i, (if hZ.eigenvalues₀ ⟨N - 1, by omega⟩ < hZ.eigenvalues i then (1 : ℝ) else 0) ≤ N ∧
    (N : ℝ) ≤
      ∑ i, (if hZ.eigenvalues₀ ⟨N - 1, by omega⟩ ≤ hZ.eigenvalues i then (1 : ℝ) else 0) := by
  set τ := hZ.eigenvalues₀ ⟨N - 1, by omega⟩
  rw [sum_eigenvalues₀ hZ (fun t => if τ < t then (1 : ℝ) else 0),
    sum_eigenvalues₀ hZ (fun t => if τ ≤ t then (1 : ℝ) else 0)]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · have hsub : univ.filter (fun j => τ < hZ.eigenvalues₀ j) ⊆
        Finset.Iio (⟨N - 1, by omega⟩ : Fin (Fintype.card m)) := by
      intro j hj
      rw [mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra h
      exact absurd (hZ.eigenvalues₀_antitone (not_lt.mp h)) (not_le.mpr hj.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    have : ((univ.filter (fun j => τ < hZ.eigenvalues₀ j)).card : ℝ) ≤ (N - 1 : ℕ) := by
      exact_mod_cast this
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    linarith
  · have hsub : Finset.Iic (⟨N - 1, by omega⟩ : Fin (Fintype.card m)) ⊆
        univ.filter (fun j => τ ≤ hZ.eigenvalues₀ j) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [mem_filter]
      exact ⟨mem_univ _, hZ.eigenvalues₀_antitone hj⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    have h3 : N - 1 + 1 = N := by omega
    simp only [h3] at this
    exact_mod_cast this

end Spectral

/-- Splitting a natural number below a sum. -/
lemma exists_split {α : Type*} [Fintype α] (r : α → ℕ) (k : ℕ)
    (hk : k ≤ ∑ a, r a) : ∃ kk : α → ℕ, (∀ a, kk a ≤ r a) ∧ ∑ a, kk a = k := by
  classical
  suffices h : ∀ s : Finset α, ∀ k ≤ ∑ a ∈ s, r a,
      ∃ kk : α → ℕ, (∀ a, kk a ≤ r a) ∧ ∑ a ∈ s, kk a = k from h univ k hk
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp only [sum_empty] at hk ⊢; omega⟩
  | insert a s ha ih =>
    intro k hk
    rw [sum_insert ha] at hk
    obtain ⟨kk, hkk, hsum⟩ := ih (k - min k (r a)) (by omega)
    refine ⟨Function.update kk a (min k (r a)), fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb; simp
      · simp [hb, hkk b]
    · rw [sum_insert ha, Function.update_self]
      rw [sum_congr rfl fun b hb => Function.update_of_ne (ne_of_mem_of_not_mem hb ha) _ _]
      omega

/-! ### The block-adapted top projection -/

section Top

variable {α : Type*} [Fintype α]

/-- **Top projection inside the blocks.** Let `Z` be Hermitian and commute with a family of mutually
orthogonal projections `E_a` summing to `I`. For `N ≤ dim`, there is a projection `Q` of trace `N`
commuting with every `E_a` such that `tr(PZ) ≤ tr(QZ)` for every `0 ⪯ P ⪯ I` of trace `N`. -/
theorem exists_top_proj {Z : Matrix m m ℂ} (hZ : Z.IsHermitian) {E : α → Matrix m m ℂ}
    (hE : ∀ a, IsProj (E a)) (horth : ∀ a b, a ≠ b → E a * E b = 0) (hsum : ∑ a, E a = 1)
    (hZE : ∀ a, Z * E a = E a * Z) {N : ℕ} (hNm : N ≤ Fintype.card m) :
    ∃ Q : Matrix m m ℂ, IsProj Q ∧ Q.trace.re = N ∧ (∀ a, Q * E a = E a * Q) ∧
      ∀ P : Matrix m m ℂ, P.PosSemidef → P ≤ 1 → P.trace.re = N →
        (P * Z).trace.re ≤ (Q * Z).trace.re := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · -- `N = 0`: `Q = 0`, and `P = 0`.
    refine ⟨0, ⟨by simp, by simp⟩, by simp [hN0], fun a => by simp, fun P hP _ htr => ?_⟩
    have hP0 : P = 0 := by
      rw [← hP.trace_eq_zero_iff]
      apply Complex.ext
      · rw [htr, hN0]; simp
      · rw [hP.isHermitian.trace_eq_sum_eigenvalues]; simp
    simp [hP0]
  set τ := hZ.eigenvalues₀ ⟨N - 1, by omega⟩ with hτ
  obtain ⟨hcA, hcB⟩ := count_above hZ hN1 hNm
  rw [← hτ] at hcA hcB
  set gp : ℝ → ℝ := fun t => if τ < t then 1 else 0
  set g0 : ℝ → ℝ := fun t => if t = τ then 1 else 0
  set Qp := cfc gp Z
  set Q0 := cfc g0 Z
  have hQp : IsProj Qp := cfc_isProj fun t => by simp only [gp]; split_ifs <;> norm_num
  have hQ0 : IsProj Q0 := cfc_isProj fun t => by simp only [g0]; split_ifs <;> norm_num
  have hQpQ0 : Qp * Q0 = 0 := by
    rw [cfc_mul_cfc, show (0 : Matrix m m ℂ) = cfc (fun _ : ℝ => (0 : ℝ)) Z by simp]
    exact cfc_congr fun t _ => by
      simp only [gp, g0]; split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num
  have hcomm : ∀ (f : ℝ → ℝ) a, cfc f Z * E a = E a * cfc f Z := fun f a =>
    (Commute.cfc_real (show Commute Z (E a) from hZE a) f).eq
  -- traces of the spectral projections
  have htrp : Qp.trace.re ≤ N := by
    rw [trace_cfc hZ]; simpa only [gp] using hcA
  have htr0 : (N : ℝ) ≤ Qp.trace.re + Q0.trace.re := by
    rw [trace_cfc hZ, trace_cfc hZ, ← sum_add_distrib]
    refine hcB.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    simp only [gp, g0]
    rcases lt_trichotomy τ (hZ.eigenvalues i) with h | h | h
    · simp [h, h.ne', h.le]
    · simp [h]
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]
  -- the blocks of the `τ`-eigenspace
  set Pa : α → Matrix m m ℂ := fun a => E a * Q0
  have hPa : ∀ a, IsProj (Pa a) := fun a => by
    refine ⟨?_, ?_⟩
    · simp only [Pa]; rw [conjTranspose_mul, hQ0.1, (hE a).1, ← hcomm]
    · have hc : Q0 * E a = E a * Q0 := hcomm g0 a
      simp only [Pa]
      rw [show E a * Q0 * (E a * Q0) = E a * (Q0 * E a) * Q0 by simp only [Matrix.mul_assoc], hc,
        show E a * (E a * Q0) * Q0 = (E a * E a) * (Q0 * Q0) by simp only [Matrix.mul_assoc],
        (hE a).2, hQ0.2]
  obtain ⟨p, hp⟩ := hQp.trace_re_nat
  have hr : ∀ a, ∃ r : ℕ, (Pa a).trace.re = r := fun a => (hPa a).trace_re_nat
  choose r hr using hr
  have hsumPa : ∑ a, Pa a = Q0 := by simp only [Pa, ← Finset.sum_mul, hsum, Matrix.one_mul]
  have hk : N - p ≤ ∑ a, r a := by
    have : Q0.trace.re = ∑ a, (r a : ℝ) := by
      rw [← hsumPa, trace_sum, Complex.re_sum]; exact sum_congr rfl fun a _ => hr a
    rw [this, hp] at htr0
    rw [hp] at htrp
    have : (N : ℝ) ≤ p + ((∑ a, r a : ℕ) : ℝ) := by push_cast; linarith
    have : N ≤ p + ∑ a, r a := by exact_mod_cast this
    omega
  obtain ⟨kk, hkk, hksum⟩ := exists_split r (N - p) hk
  have hW : ∀ a, ∃ W : Matrix m (Fin (kk a)) ℂ, Wᴴ * W = 1 ∧ Pa a * W = W := fun a =>
    (hPa a).exists_isometry (Fin (kk a)) (by rw [hr a, Fintype.card_fin]; exact_mod_cast hkk a)
  choose W hWiso hWin using hW
  set Q1 : α → Matrix m m ℂ := fun a => W a * (W a)ᴴ
  have hQ1 : ∀ a, IsProj (Q1 a) := fun a => isProj_of_isometry (hWiso a)
  have hPQ1 : ∀ a, Pa a * Q1 a = Q1 a := fun a => by
    simp only [Q1]; rw [← Matrix.mul_assoc, hWin]
  have hQ1P : ∀ a, Q1 a * Pa a = Q1 a := fun a => by
    have := congrArg conjTranspose (hPQ1 a)
    rwa [conjTranspose_mul, (hPa a).1, (hQ1 a).1] at this
  -- `E_b Q1_a = Q1_a E_b`, and both are `Q1_a` or `0`.
  have hEP : ∀ a b, E b * Pa a = if a = b then Pa a else 0 := fun a b => by
    simp only [Pa]
    split_ifs with h
    · subst h; rw [← Matrix.mul_assoc, (hE a).2]
    · rw [← Matrix.mul_assoc, horth b a (Ne.symm h), Matrix.zero_mul]
  have hPE : ∀ a b, Pa a * E b = if a = b then Pa a else 0 := fun a b => by
    simp only [Pa]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
    split_ifs with h
    · subst h; rw [(hE a).2]
    · rw [horth a b h, Matrix.zero_mul]
  have hEQ1 : ∀ a b, E b * Q1 a = Q1 a * E b := fun a b => by
    have h1 : E b * Q1 a = if a = b then Q1 a else 0 := by
      conv_lhs => rw [← hPQ1 a]
      rw [← Matrix.mul_assoc, hEP]
      split_ifs
      · exact hPQ1 a
      · exact Matrix.zero_mul _
    have h2 : Q1 a * E b = if a = b then Q1 a else 0 := by
      conv_lhs => rw [← hQ1P a]
      rw [Matrix.mul_assoc, hPE]
      split_ifs
      · exact hQ1P a
      · exact Matrix.mul_zero _
    rw [h1, h2]
  have hQpPa : ∀ a, Qp * Pa a = 0 := fun a => by
    simp only [Pa]; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hQpQ0, Matrix.mul_zero]
  have hQpQ1 : ∀ a, Qp * Q1 a = 0 := fun a => by
    rw [← hPQ1 a, ← Matrix.mul_assoc, hQpPa, Matrix.zero_mul]
  have hQ1Qp : ∀ a, Q1 a * Qp = 0 := fun a => by
    have := congrArg conjTranspose (hQpQ1 a)
    rwa [conjTranspose_mul, hQp.1, (hQ1 a).1, conjTranspose_zero] at this
  have hQ1Q1 : ∀ a b, a ≠ b → Q1 a * Q1 b = 0 := fun a b hab => by
    rw [← hQ1P a, ← hPQ1 b, Matrix.mul_assoc, ← Matrix.mul_assoc (Pa a)]
    have : Pa a * Pa b = 0 := by
      simp only [Pa] at hPE ⊢
      rw [← Matrix.mul_assoc, hPE a b, ite_eq_right_iff.mpr (fun h => absurd h hab),
        Matrix.zero_mul]
    rw [this, Matrix.zero_mul, Matrix.mul_zero]
  set Q := Qp + ∑ a, Q1 a
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Q, conjTranspose_add, conjTranspose_sum, hQp.1, fun a => (hQ1 a).1]
  · simp only [Q, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, hQp.2, hQpQ1,
      hQ1Qp, sum_const_zero, add_zero, zero_add]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => hQ1Q1 b a hb) (by simp), (hQ1 a).2]
  · simp only [Q, trace_add, trace_sum, Complex.add_re, Complex.re_sum, Q1,
      trace_mul_conjTranspose_self (hWiso _), Fintype.card_fin, Complex.natCast_re, hp]
    rw [← Nat.cast_sum, hksum]
    have : p ≤ N := by rw [hp] at htrp; exact_mod_cast htrp
    push_cast [this]; ring
  · intro b
    have hQpE : Qp * E b = E b * Qp := hcomm gp b
    simp only [Q, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, hQpE,
      fun a => (hEQ1 a b).symm]
  · intro P hP hP1 htrP
    -- `Z − τ = G − H` with `G, H ⪰ 0`
    set G := cfc (fun t => max (t - τ) 0) Z
    set H := cfc (fun t => max (τ - t) 0) Z
    have hG : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg fun t _ => le_max_right _ _)
    have hHp : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg fun t _ => le_max_right _ _)
    have hZsplit : Z = G - H + (τ : ℂ) • 1 := by
      have h1 : G - H + (τ : ℂ) • 1 = cfc (fun t => max (t - τ) 0 - max (τ - t) 0 + τ) Z := by
        rw [cfc_add _ _ _ ((Z.finite_real_spectrum).continuousOn _)
          ((Z.finite_real_spectrum).continuousOn _), cfc_sub _ _ _
          ((Z.finite_real_spectrum).continuousOn _) ((Z.finite_real_spectrum).continuousOn _),
          cfc_const τ Z hZ.isSelfAdjoint]
        simp [Algebra.algebraMap_eq_smul_one, G, H]
      rw [h1]
      conv_lhs => rw [← cfc_id' ℝ Z hZ.isSelfAdjoint]
      exact cfc_congr fun t _ => by
        rcases le_total t τ with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hQpG : Qp * (G - H) = G := by
      rw [Matrix.mul_sub, cfc_mul_cfc, cfc_mul_cfc, ← cfc_sub _ _ _
        ((Z.finite_real_spectrum).continuousOn _) ((Z.finite_real_spectrum).continuousOn _)]
      exact cfc_congr fun t _ => by
        simp only [gp]
        split_ifs with h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith : t - τ ≤ 0)]; ring
    have hQ0G : Q0 * (G - H) = 0 := by
      rw [Matrix.mul_sub, cfc_mul_cfc, cfc_mul_cfc, ← cfc_sub _ _ _
        ((Z.finite_real_spectrum).continuousOn _) ((Z.finite_real_spectrum).continuousOn _),
        show (0 : Matrix m m ℂ) = cfc (fun _ : ℝ => (0 : ℝ)) Z by simp]
      exact cfc_congr fun t _ => by
        simp only [g0]; split_ifs with h
        · subst h; simp
        · simp
    have hQ1G : ∀ a, Q1 a * (G - H) = 0 := fun a => by
      have hPG : Pa a * (G - H) = 0 := by
        simp only [Pa]; rw [Matrix.mul_assoc, hQ0G, Matrix.mul_zero]
      rw [← hQ1P a, Matrix.mul_assoc, hPG, Matrix.mul_zero]
    have hQG : Q * (G - H) = G := by
      simp only [Q, Matrix.add_mul, Matrix.sum_mul, hQpG, hQ1G, sum_const_zero, add_zero]
    have htrQ : Q.trace.re = N := by
      simp only [Q, trace_add, trace_sum, Complex.add_re, Complex.re_sum, Q1,
        trace_mul_conjTranspose_self (hWiso _), Fintype.card_fin, Complex.natCast_re, hp]
      rw [← Nat.cast_sum, hksum]
      have : p ≤ N := by rw [hp] at htrp; exact_mod_cast htrp
      push_cast [this]; ring
    have hlin : ∀ X : Matrix m m ℂ, X.trace.re = N → (X * Z).trace.re =
        (X * (G - H)).trace.re + τ * N := fun X hX => by
      rw [hZsplit, Matrix.mul_add, trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
        trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hX]
    rw [hlin P htrP, hlin Q htrQ, hQG]
    have h1 : 0 ≤ (P * H).trace.re := re_trace_mul_nonneg hP hHp
    have h2 : 0 ≤ ((1 - P) * G).trace.re :=
      re_trace_mul_nonneg (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hP1)) hG
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.one_mul] at h2
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    linarith

end Top

/-! ### Lemma 6.1 -/

omit [DecidableEq m] in
lemma psd_eq_zero_of_trace_re {X : Matrix m m ℂ} (hX : X.PosSemidef) (h : X.trace.re = 0) :
    X = 0 := by
  rw [← hX.trace_eq_zero_iff]
  exact Complex.ext h (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm

omit [DecidableEq m] in
lemma psd_trace_im {X : Matrix m m ℂ} (hX : X.PosSemidef) : X.trace.im = 0 :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm

section Main

variable {α : Type*} [Fintype α]

/-- Projections summing to `I` are mutually orthogonal. -/
theorem orth_of_sum_one {E : α → Matrix m m ℂ} (hE : ∀ a, IsProj (E a)) (hsum : ∑ a, E a = 1)
    (a b : α) (hab : a ≠ b) : E a * E b = 0 := by
  classical
  -- `∑_{c ≠ b} tr((E_c E_b)^* (E_c E_b)) = 0`
  have hX : ∀ c, (E c * E b)ᴴ * (E c * E b) = E b * E c * E b := fun c => by
    rw [conjTranspose_mul, (hE b).1, (hE c).1, Matrix.mul_assoc, ← Matrix.mul_assoc (E c),
      (hE c).2, Matrix.mul_assoc]
  have htot : ∑ c, (E b * E c * E b) = E b := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, (hE b).2]
  have hsplit := Finset.add_sum_erase univ (fun c => E b * E c * E b) (mem_univ b)
  simp only [htot, (hE b).2] at hsplit
  have hzero : ∑ c ∈ univ.erase b, (E b * E c * E b).trace.re = 0 := by
    have : ∑ c ∈ univ.erase b, E b * E c * E b = 0 := by
      have := congrArg (· - E b) hsplit
      simpa using this
    rw [← Complex.re_sum, ← trace_sum, this, trace_zero, Complex.zero_re]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
    rw [← hX]; exact (posSemidef_conjTranspose_mul_self _).trace_nonneg |> fun h =>
      (Complex.nonneg_iff.mp h).1] at hzero
  have := hzero a (mem_erase.mpr ⟨hab, mem_univ a⟩)
  rw [← hX] at this
  exact Matrix.conjTranspose_mul_self_eq_zero.mp
    (psd_eq_zero_of_trace_re (posSemidef_conjTranspose_mul_self _) this)

/-- **Lemma 6.1 (rounding an isometry).** Let `V` be an isometry, `E_a` orthogonal projections
summing to `I`, and `ρ` a state. There is an isometry `W` such that the `W^* E_a W` form a
projective measurement and `tr((V − W) ρ (V − W)^*) ≤ 2 (1 − ∑_a tr(ρ M_a²))`, where
`M_a = V^* E_a V`. -/
theorem round_isometry {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) {E : α → Matrix m m ℂ} (hE : ∀ a, IsProj (E a)) (hsum : ∑ a, E a = 1)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    ∃ W : Matrix m n ℂ, Wᴴ * W = 1 ∧ (∀ a, IsProj (Wᴴ * E a * W)) ∧
      ∑ a, Wᴴ * E a * W = 1 ∧
      ((V - W) * ρ * (V - W)ᴴ).trace.re ≤
        2 * (1 - ∑ a, (ρ * ((Vᴴ * E a * V) * (Vᴴ * E a * V))).trace.re) := by
  classical
  have horth := orth_of_sum_one hE hsum
  -- the matrix `Z`
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = V * ρ * Vᴴ := ⟨_, rfl⟩
  have hY : Y.PosSemidef := by
    simpa only [hYdef, conjTranspose_conjTranspose] using hρ.mul_mul_conjTranspose_same V
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = ∑ a, E a * Y * E a := ⟨_, rfl⟩
  have hZpsd : Z.PosSemidef := by
    rw [hZdef]
    exact posSemidef_sum _ fun a _ => by
      simpa only [(hE a).1] using hY.mul_mul_conjTranspose_same (E a)
  have hZE : ∀ b, Z * E b = E b * Z := fun b => by
    have h1 : Z * E b = E b * Y * E b := by
      rw [hZdef, Finset.sum_mul, Finset.sum_eq_single b]
      · rw [Matrix.mul_assoc, (hE b).2]
      · intro c _ hc; rw [Matrix.mul_assoc, horth c b hc, Matrix.mul_zero]
      · simp
    have h2 : E b * Z = E b * Y * E b := by
      rw [hZdef, Finset.mul_sum, Finset.sum_eq_single b]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hE b).2]
      · intro c _ hc
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, horth b c (Ne.symm hc), Matrix.zero_mul,
          Matrix.zero_mul]
      · simp
    rw [h1, h2]
  -- dimensions
  have hP := isProj_of_isometry hV
  have htrP : (V * Vᴴ).trace = Fintype.card n := trace_mul_conjTranspose_self hV
  have hNm : Fintype.card n ≤ Fintype.card m := by
    have := (hP.one_sub.posSemidef).trace_nonneg
    rw [trace_sub, htrP, trace_one] at this
    have := (Complex.nonneg_iff.mp this).1
    simp only [Complex.sub_re, Complex.natCast_re] at this
    exact_mod_cast (sub_nonneg.mp this)
  obtain ⟨Q, hQ, htrQ, hQE, hQopt⟩ :=
    exists_top_proj hZpsd.isHermitian hE horth hsum hZE hNm
  have hEQE : ∀ a, E a * Q * E a = E a * Q := fun a => by
    rw [Matrix.mul_assoc, hQE a, ← Matrix.mul_assoc, (hE a).2]
  -- `W₀ W₀^* = Q`
  obtain ⟨W₀, hW₀, hQW₀⟩ := hQ.exists_isometry n htrQ.ge
  have hWW : W₀ * W₀ᴴ = Q := by
    refine IsProj.eq_of_le_of_trace hQ (isProj_of_isometry hW₀)
      (by rw [← Matrix.mul_assoc, hQW₀]) ?_
    rw [trace_mul_conjTranspose_self hW₀]
    exact Complex.ext (by rw [htrQ]; simp) (by rw [psd_trace_im hQ.posSemidef]; simp)
  -- polar factor
  obtain ⟨T, hTdef⟩ : ∃ T, T = W₀ᴴ * V := ⟨_, rfl⟩
  obtain ⟨U, hU, hUT⟩ := Matrix.exists_unitary_mul_abs_eq T
  have hU1 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU2 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  rw [star_eq_conjTranspose] at hU1 hU2
  obtain ⟨W, hWdef⟩ : ∃ W, W = W₀ * U := ⟨_, rfl⟩
  have hWiso : Wᴴ * W = 1 := by
    rw [hWdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₀ᴴ, hW₀, Matrix.one_mul,
      hU1]
  have hWQ : W * Wᴴ = Q := by
    rw [hWdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hWW]
  have hQW : Q * W = W := by rw [hWdef, ← Matrix.mul_assoc, hQW₀]
  refine ⟨W, hWiso, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, (hE a).1, Matrix.mul_assoc]
  · calc Wᴴ * E a * W * (Wᴴ * E a * W) = Wᴴ * (E a * (W * Wᴴ) * E a) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * E a * (Q * W) := by rw [hWQ, hEQE]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * E a * W := by rw [hQW]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one, hWiso]
  · -- the bound
    obtain ⟨A, hAdef⟩ : ∃ A, A = CFC.abs T := ⟨_, rfl⟩
    have hA : 0 ≤ A := hAdef ▸ CFC.abs_nonneg T
    have hAh : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian.eq
    have hWV : Wᴴ * V = A := by
      rw [hWdef, conjTranspose_mul, Matrix.mul_assoc, ← hTdef, ← hUT, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, hAdef]
    have hVW : Vᴴ * W = A := by
      have := congrArg conjTranspose hWV
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, hAh] at this
    have hexp : ((V - W) * ρ * (V - W)ᴴ).trace.re = 2 - 2 * (ρ * A).trace.re := by
      have : (V - W)ᴴ * (V - W) = 1 - A - A + 1 := by
        rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hV, hVW, hWV,
          hWiso]
        abel
      rw [trace_mul_cycle, this, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
        trace_add, trace_sub, trace_sub, trace_mul_comm A ρ, hρ1]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
      ring
    -- `B = T^* T = V^* Q V ⪯ A`
    obtain ⟨B, hBdef'⟩ : ∃ B, B = star T * T := ⟨_, rfl⟩
    have hBdef : B = Vᴴ * Q * V := by
      rw [hBdef', hTdef, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        ← hWW]
      simp only [Matrix.mul_assoc]
    have hB0 : 0 ≤ B := hBdef' ▸ star_mul_self_nonneg T
    have hB1 : B ≤ 1 := by
      rw [← sub_nonneg, hBdef]
      have := (hQ.one_sub.posSemidef).conjTranspose_mul_mul_same V
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV] at this
      exact this.nonneg
    have hAB : 0 ≤ A - B := by
      have hAs : A = cfc Real.sqrt B := by
        rw [hAdef, CFC.abs, ← hBdef', CFC.sqrt_eq_real_sqrt B hB0, cfcₙ_eq_cfc]
      have hBs : B = cfc (fun t : ℝ => t) B :=
        (cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB0)).symm
      rw [hAs]
      nth_rewrite 2 [hBs]
      rw [← cfc_sub _ _ _ ((B.finite_real_spectrum).continuousOn _)
        ((B.finite_real_spectrum).continuousOn _)]
      refine cfc_nonneg fun t ht => ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hB0 ht
      have ht1 : t ≤ 1 := (CFC.le_one_iff B (IsSelfAdjoint.of_nonneg hB0)).mp hB1 t ht
      have h1 := Real.sq_sqrt ht0
      have h2 := Real.sqrt_nonneg t
      have h3 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
      nlinarith
    have hρA : (ρ * B).trace.re ≤ (ρ * A).trace.re := by
      have := re_trace_mul_nonneg hρ (Matrix.nonneg_iff_posSemidef.mp hAB)
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
      linarith
    -- `tr(ρ B) = tr(Q Y) = tr(Q Z)`
    have hQY : (ρ * B).trace = (Q * Y).trace := by
      rw [hBdef, hYdef]
      calc (ρ * (Vᴴ * Q * V)).trace = ((Vᴴ * Q * V) * ρ).trace := trace_mul_comm _ _
        _ = (Vᴴ * (Q * V * ρ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * V * ρ) * Vᴴ).trace := trace_mul_comm _ _
        _ = (Q * (V * ρ * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
    have hZQ : (Q * Z).trace = (Q * Y).trace := by
      rw [hZdef, Finset.mul_sum, trace_sum]
      have : ∀ a, (Q * (E a * Y * E a)).trace = (E a * Q * Y).trace := fun a => by
        calc (Q * (E a * Y * E a)).trace = ((Q * E a * Y) * E a).trace := by
              simp only [Matrix.mul_assoc]
          _ = (E a * (Q * E a * Y)).trace := trace_mul_comm _ _
          _ = ((E a * Q * E a) * Y).trace := by simp only [Matrix.mul_assoc]
          _ = (E a * Q * Y).trace := by rw [hEQE a]
      rw [sum_congr rfl fun a _ => this a, ← trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, hsum,
        Matrix.one_mul]
    -- `tr(V V^* Z) = ∑_a tr(ρ M_a²)`
    have hPZ : ((V * Vᴴ) * Z).trace =
        ∑ a, (ρ * ((Vᴴ * E a * V) * (Vᴴ * E a * V))).trace := by
      rw [hZdef, Finset.mul_sum, trace_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hYdef]
      calc (V * Vᴴ * (E a * (V * ρ * Vᴴ) * E a)).trace =
            (V * ((Vᴴ * E a * V) * ρ * (Vᴴ * E a))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Vᴴ * E a * V) * ρ * (Vᴴ * E a) * V).trace := trace_mul_comm _ _
        _ = ((Vᴴ * E a * V) * (ρ * (Vᴴ * E a * V))).trace := by simp only [Matrix.mul_assoc]
        _ = ((ρ * (Vᴴ * E a * V)) * (Vᴴ * E a * V)).trace := trace_mul_comm _ _
        _ = (ρ * ((Vᴴ * E a * V) * (Vᴴ * E a * V))).trace := by simp only [Matrix.mul_assoc]
    have hopt := hQopt (V * Vᴴ) hP.posSemidef hP.le_one (by rw [htrP]; simp)
    rw [hPZ, Complex.re_sum, hZQ, ← hQY] at hopt
    rw [hexp]
    linarith

end Main

end Papers.LowTotalDegree.Round
