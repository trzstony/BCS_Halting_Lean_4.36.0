module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseTelescoping
public import Papers.LowTotalDegree.BCSHalting.CVYBaseWeightLaw
public import Papers.LowTotalDegree.BCSHalting.CVYBaseDilution
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-! Same-dimensional uniform generator extension: exact squared distance
propagation from the designated basis through prefixes and split slices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVYFullWordWalk
open scoped BigOperators Matrix.Norms.Frobenius

variable {D : Type} [Fintype D] [DecidableEq D]
variable {k : ℕ}
local notation "Mat" => Matrix D D ℂ

def generatorError (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (v : Binary k) :=
  generatorDistance U π v ^ 2

theorem generatorError_nonneg (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (v : Binary k) :
    0 ≤ generatorError U π v := sq_nonneg _

def basisErrorMean (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) : ℝ :=
  𝔼 i : Fin k, generatorError U π (standard i)

def sliceErrorMean (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (h : ℕ) : ℝ :=
  𝔼 v : weightSlice k h, generatorError U π v.val

def splitDefectMean (U : Binary k → unitary Mat) (h : ℕ) : ℝ :=
  𝔼 x : splitIndex k h, hsSq ((eval U (splitWord x.1.val x.2.val)).val - 1)

theorem sliceError_recurrence (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) {h : ℕ} (hh : 1 ≤ h) (hk : h ≤ k) :
    sliceErrorMean U π h ≤
      3 * (basisErrorMean U π + sliceErrorMean U π (h - 1) + splitDefectMean U h) := by
  have hm : (𝔼 x : splitIndex k h, generatorError U π x.1.val) ≤
      𝔼 x : splitIndex k h, (3 : ℝ) * (generatorError U π (standard x.2.val) +
        generatorError U π ((splitDeleteEquiv hh) x).1.val +
        hsSq ((eval U (splitWord x.1.val x.2.val)).val - 1)) := by
    exact expect_le_expect fun x _ => split_error_bound U h0 π x.1.val x.2.val
  rw [split_original_uniform hh (fun v => generatorError U π v.val)] at hm
  simp only [← smul_eq_mul (3 : ℝ), ← smul_expect, expect_add_distrib] at hm
  rw [split_basis_uniform hh hk (fun i => generatorError U π (standard i)),
    split_remainder_uniform hh hk (fun v => generatorError U π v.val)] at hm
  exact hm

theorem basis_pointwise (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (i : Fin k) :
    generatorError U π (standard i) ≤ k * basisErrorMean U π := by
  have h := single_le_sum
    (f := fun j : Fin k => generatorError U π (standard j))
    (fun j _ => generatorError_nonneg U π (standard j)) (mem_univ i)
  rw [← Fintype.card_mul_expect, Fintype.card_fin] at h
  exact h

/-- On every nonzero prefix, the total distance is obtained by a single
telescoping estimate rather than exponentially amplifying squared errors. -/
theorem prefixError_sum_le (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (initial : Finset (Binary k))
    (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hbasis : basisErrorMean U π ≤ B)
    (hrel : ∀ v ∈ initial, ∀ i ∈ support v, hsSq ((eval U (prefixWord v i)).val - 1) ≤ E) :
    (∑ v ∈ prefixSet initial, generatorError U π v) ≤
      (prefixSet initial).card * (2 * (k : ℝ) ^ 2 * ((k : ℝ) * B + E)) := by
  let b := Real.sqrt ((k : ℝ) * B)
  let e := Real.sqrt E
  have hbasis' (i : Fin k) : generatorDistance U π (standard i) ≤ b := by
    apply Real.le_sqrt_of_sq_le
    exact (basis_pointwise U π i).trans (mul_le_mul_of_nonneg_left hbasis (Nat.cast_nonneg _))
  have hrel' (v : Binary k) (hv : v ∈ initial) (i : Fin k) (hi : i ∈ support v) :
      hsLength ((eval U (prefixWord v i)).val - 1) ≤ e := by
    apply Real.le_sqrt_of_sq_le
    rw [hsLength_sq]
    exact hrel v hv i hi
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨v, hv, hm⟩ := mem_biUnion.mp (mem_erase.mp hx).2
  obtain ⟨r, _, rfl⟩ := mem_image.mp hm
  have hr : r.val ≤ k := Nat.le_of_lt_succ r.isLt
  have htel := prefix_distance_bound U h0 π v e b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hrel' v hv) hbasis' r.val hr
  have hs : generatorDistance U π (prefixVector v r.val) ≤ (k : ℝ) * (b + e) :=
    htel.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity))
  have hs2 := pow_le_pow_left₀ (hsLength_nonneg _) hs 2
  change generatorError U π (prefixVector v r.val) ≤ _ at hs2
  refine hs2.trans ?_
  rw [mul_pow]
  have hsbe : (b + e) ^ 2 ≤ 2 * ((k : ℝ) * B + E) := by
    have hb2 : b ^ 2 = (k : ℝ) * B := Real.sq_sqrt (by positivity)
    have he2 : e ^ 2 = E := Real.sq_sqrt hE
    nlinarith [sq_nonneg (b - e)]
  exact (mul_le_mul_of_nonneg_left hsbe (sq_nonneg (k : ℝ))).trans_eq (by ring)

private theorem weight_one_standard_aux {v : Binary k} (hv : weight v = 1) :
    ∃ i : Fin k, v = standard i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hv
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [standard_apply_same]
    apply bit_eq_one_of_ne_zero
    exact mem_support.mp (hi ▸ mem_singleton_self i)
  · rw [standard_apply_other hj]
    by_contra! hz
    have hh := mem_support.mpr hz
    rw [hi, mem_singleton] at hh
    exact hj hh

def weightOneEquiv : Fin k ≃ weightSlice k 1 :=
  Equiv.ofBijective (fun i => ⟨standard i, standard_weight i⟩) (by
    constructor
    · intro i j he
      by_contra hij
      have h := congrArg (fun v : weightSlice k 1 => v.val j) he
      change standard i j = standard j j at h
      rw [standard_apply_other (Ne.symm hij), standard_apply_same] at h
      exact zero_ne_one h
    · intro v
      obtain ⟨i, hi⟩ := weight_one_standard_aux v.property
      exact ⟨i, Subtype.ext hi.symm⟩)

theorem sliceError_basis_eq (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) :
    sliceErrorMean U π 1 = basisErrorMean U π :=
  (Fintype.expect_equiv weightOneEquiv _ _ (fun _ => rfl)).symm

/-- The manuscript's fixed-height induction, with an explicit geometric
constant depending only on the fixed number of Hamming slices. -/
theorem sliceError_closed (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (J : ℕ) (C ε : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hb : basisErrorMean U π ≤ C * ε)
    (hs : ∀ h, 2 ≤ h → h ≤ min J k → splitDefectMean U h ≤ 4 * J * ε)
    (h : ℕ) (h₁ : 1 ≤ h) (h₂ : h ≤ min J k) :
    sliceErrorMean U π h ≤ (C + 4 * J) * (4 : ℝ) ^ h * ε := by
  have hZ : 0 ≤ (C + 4 * J) * ε := by positivity
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh : h = 1
    · subst h
      rw [sliceError_basis_eq, pow_one]
      exact hb.trans (by
        have hJ : (0 : ℝ) ≤ 4 * (J : ℝ) := by positivity
        nlinarith [mul_nonneg hJ he, mul_nonneg hC he])
    have hx : 2 ≤ h := by omega
    have hsub := ih (h - 1) (by omega) (by omega) (by omega)
    have hrec := sliceError_recurrence U h0 π h₁ (h₂.trans (min_le_right ..))
    have had := hs h hx h₂
    have hpow : (3 : ℝ) ≤ 4 ^ (h - 1) := by
      calc
        _ ≤ (4 : ℝ) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hpow hZ
    have hpw : (4 : ℝ) ^ h = (4 : ℝ) ^ (h - 1) * 4 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpw]
    nlinarith only [hrec, hsub, hb, had, hmul]

theorem prefixRelators_size (initial : Finset (Binary k)) :
    (prefixRelators initial).card ≤ initial.card * k := by
  unfold prefixRelators
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ initial, k := by
      apply sum_le_sum
      intro x _
      exact card_image_le.trans ((card_le_univ (support x)).trans_eq (Fintype.card_fin k))
    _ = _ := sum_const_nat (fun _ _ => rfl)

/-- Convert the exact prefix budget into an explicit polynomial,
with exponent fixed before the Hamming-slice cutoff is chosen. -/
theorem prefixError_polynomial (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (initial : Finset (Binary k))
    (hk : 0 < k) (b : ℕ) (H C ε : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (ha : (initial.card : ℝ) ≤ H * (k : ℝ) ^ b) (hb : basisErrorMean U π ≤ C * ε)
    (hrel : ∀ v ∈ initial, ∀ i ∈ support v,
      hsSq ((eval U (prefixWord v i)).val - 1) ≤ 4 * (prefixRelators initial).card * ε) :
    (∑ v ∈ prefixSet initial, generatorError U π v) ≤
      16 * H * (C + H) * (k : ℝ) ^ (2 * b + 4) * ε := by
  have h := prefixError_sum_le U h0 π initial (C * ε) (4 * (prefixRelators initial).card * ε)
    (by positivity) (by positivity) hb hrel
  have hp : ((prefixSet initial).card : ℝ) ≤ initial.card * (k + 1) := by
    exact_mod_cast prefixSet_size initial
  have hm : ((prefixRelators initial).card : ℝ) ≤ initial.card * k := by
    exact_mod_cast prefixRelators_size initial
  refine h.trans ?_
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₂ : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have hab : (C : ℝ) + initial.card ≤ (C + H) * (k : ℝ) ^ b := by
    have hpp := one_le_pow₀ hk₁ (n := b)
    nlinarith [mul_le_mul_of_nonneg_left hpp hC]
  calc
    _ ≤ ((initial.card : ℝ) * (k + 1)) * (2 * (k : ℝ) ^ 2 *
        ((k : ℝ) * (C * ε) + 4 * (initial.card * (k : ℝ)) * ε)) := by
      gcongr
    _ ≤ 16 * (initial.card : ℝ) * (C + initial.card) * (k : ℝ) ^ 4 * ε := by
      calc
        _ ≤ ((initial.card : ℝ) * (2 * k)) * (2 * (k : ℝ) ^ 2 *
            ((k : ℝ) * (C * ε) + 4 * (initial.card * (k : ℝ)) * ε)) := by gcongr
        _ ≤ (16 * (initial.card : ℝ) * (C + initial.card) * (k : ℝ) ^ 4 * ε) := by
          have hpos : 0 ≤ (initial.card : ℝ) * C * (k : ℝ) ^ 4 * ε := by positivity
          nlinarith only [hpos]
    _ ≤ _ := by
      calc
        _ ≤ 16 * (H * (k : ℝ) ^ b) * ((C + H) * (k : ℝ) ^ b) * (k : ℝ) ^ 4 * ε := by
          gcongr
        _ = _ := by rw [pow_add, two_mul, pow_add]; ring

abbrev lowHeight (k J : ℕ) := ↑(Icc 1 (min J k))

def lowSliceEquiv (k J : ℕ) : ↑(lowWeight (k := k) J) ≃ (Σ h : lowHeight k J, weightSlice k h.val)
    where
  toFun v := by
    have hv := (mem_filter.mp v.property).2
    let t : lowHeight k J := ⟨weight v.val, mem_Icc.mpr ⟨hv.1, le_min hv.2
      ((card_le_univ (support v.val)).trans_eq (Fintype.card_fin k))⟩⟩
    exact ⟨t, ⟨v.val, rfl⟩⟩
  invFun x := by
    have hx := mem_Icc.mp x.1.property
    exact ⟨x.2.val, mem_filter.mpr ⟨mem_univ _, by
      rw [x.2.property]; exact ⟨hx.1, hx.2.trans (min_le_left ..)⟩⟩⟩
  left_inv v := Subtype.ext rfl
  right_inv x := by
    rcases x with ⟨⟨h, hh⟩, ⟨v, hv⟩⟩
    change weight v = h at hv
    subst h
    rfl

theorem lowWeightError_sum_le (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (J : ℕ) (C : ℝ)
    (h : ∀ h, 1 ≤ h → h ≤ min J k → sliceErrorMean U π h ≤ C) :
    (∑ v ∈ lowWeight J, generatorError U π v) ≤ ((lowWeight (k := k) J).card : ℝ) * C := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (lowSliceEquiv k J), Fintype.card_sigma,
    Nat.cast_sum, sum_mul, ← sum_coe_sort]
  have hsum : (∑ v : ↑(lowWeight J), generatorError U π v.val) =
      ∑ x : (Σ h : lowHeight k J, weightSlice k h.val), generatorError U π x.2.val :=
    Fintype.sum_equiv (lowSliceEquiv k J) _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_sigma]
  refine sum_le_sum fun j _ => ?_
  have hh := mem_Icc.mp j.property
  have ht := mul_le_mul_of_nonneg_left (h j.val hh.1 hh.2)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (weightSlice k j.val)))
  change ((Fintype.card (weightSlice k j.val) : ℝ) *
    (𝔼 x : weightSlice k j.val, generatorError U π x.val)) ≤ _ at ht
  rw [Fintype.card_mul_expect] at ht
  exact ht

def uniformExtensionConstant (H C : ℝ) (B J : ℕ) : ℝ :=
  16 * H * (C + H) * ((2 * (J : ℝ)) ^ (2 * B + 4) + 2 ^ J * J.factorial) +
    (C + 4 * J) * 4 ^ J

/-- Uniform same-dimension extension, after only the local input
defect estimates for the concrete law and its score. -/
theorem generatorError_uniform_extension (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (initial : Finset (Binary k))
    (hk : 0 < k) (B J : ℕ) (hJ : 2 * B + 4 ≤ J)
    (H C ε : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (ha : (initial.card : ℝ) ≤ H * (k : ℝ) ^ B) (hb : basisErrorMean U π ≤ C * ε)
    (hp : ∀ v ∈ initial, ∀ i ∈ support v,
      hsSq ((eval U (prefixWord v i)).val - 1) ≤ 4 * (prefixRelators initial).card * ε)
    (hs : ∀ h, 2 ≤ h → h ≤ min J k → splitDefectMean U h ≤ 4 * J * ε) :
    (𝔼 v ∈ baseGenerators initial J, generatorError U π v) ≤
      uniformExtensionConstant H C B J * ε := by
  classical
  let S := baseGenerators initial J
  let C₁ := 16 * H * (C + H)
  let C₂ := (C + 4 * (J : ℝ)) * 4 ^ J
  let C₃ := (2 * (J : ℝ)) ^ (2 * B + 4) + 2 ^ J * (J.factorial : ℝ)
  have hlarge : 1 ≤ J := by omega
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast base_card_pos initial hk hlarge
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hlow (h : ℕ) (h₁ : 1 ≤ h) (h₂ : h ≤ min J k) : sliceErrorMean U π h ≤ C₂ * ε := by
    have hbase := sliceError_closed U h0 π J C ε hC he hb hs h h₁ h₂
    have hpw : (4 : ℝ) ^ h ≤ 4 ^ J :=
      pow_le_pow_right₀ (by norm_num) (h₂.trans (min_le_left ..))
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpw (by positivity)) he)
  have hslo := lowWeightError_sum_le U π J (C₂ * ε) hlow
  have hpre := prefixError_polynomial U h0 π initial hk B H C ε hH hC he ha hb hp
  have hprediv := polynomial_prefix_dilution (B := 2 * B + 4) initial hk hlarge hJ
  change (k : ℝ) ^ (2 * B + 4) / (S.card : ℝ) ≤ C₃ at hprediv
  have hpred := (div_le_iff₀ hcard).mp hprediv
  have hlows : ((lowWeight (k := k) J).card : ℝ) ≤ S.card := by
    exact_mod_cast card_le_card (subset_union_right : lowWeight J ⊆ S)
  have happ :
      (∑ v ∈ S, generatorError U π v) ≤
        (∑ v ∈ prefixSet initial, generatorError U π v) +
          ∑ v ∈ lowWeight J, generatorError U π v := by
    unfold S baseGenerators
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun v _ => generatorError_nonneg U π v)
  change (𝔼 v ∈ S, generatorError U π v) ≤ (C₁ * C₃ + C₂) * ε
  rw [expect_eq_sum_div_card]
  apply (div_le_iff₀ hcard).mpr
  refine happ.trans ((add_le_add hpre hslo).trans ?_)
  have hpre' := mul_le_mul_of_nonneg_left hpred (mul_nonneg hC₁ he)
  have hlow' := mul_le_mul_of_nonneg_right hlows (mul_nonneg hC₂ he)
  change C₁ * (k : ℝ) ^ (2 * B + 4) * ε + _ ≤ _
  nlinarith only [hpre', hlow']

end Papers.LowTotalDegree.BCSHalting.CVYBase
