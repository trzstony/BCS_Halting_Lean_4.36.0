module

public import Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate
public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Weights of the local systems in the halting-to-LCS reduction:
one half for the original relators and one quarter for each marker system. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSLocalSystemWeights

open Finset
open scoped BigOperators

variable {R I : Type} [Fintype R] [Fintype I] [DecidableEq I]

def systemWeight (ν : R → ℝ) : R ⊕ Bool → ℝ
  | .inl r => ν r / 2
  | .inr _ => 1 / 4

def rowWeight (ν : R → ℝ) (rows : R ⊕ Bool → Finset I) (i : I) : ℝ :=
  ∑ s, if i ∈ rows s then systemWeight ν s / (rows s).card else 0

theorem rowWeight_apply (ν : R → ℝ) (rows : R ⊕ Bool → Finset I) (b : I → ℝ) :
    (∑ i, rowWeight ν rows i * b i) =
      ∑ s, systemWeight ν s / (rows s).card * ∑ i ∈ rows s, b i := by
  unfold rowWeight
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  ext i
  simp

omit [Fintype R] in
theorem systemWeight_nonneg (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r) (s : R ⊕ Bool) :
    0 ≤ systemWeight ν s := by
  rcases s with r | b
  · exact div_nonneg (hν r) (by norm_num)
  · norm_num [systemWeight]

omit [Fintype I] in
theorem rowWeight_nonneg (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (rows : R ⊕ Bool → Finset I) (i : I) : 0 ≤ rowWeight ν rows i := by
  unfold rowWeight
  apply Finset.sum_nonneg
  intro s _
  split
  · exact div_nonneg (systemWeight_nonneg ν hν s) (by positivity)
  · exact le_rfl

theorem systemWeight_normalized (ν : R → ℝ) (hν : ∑ r, ν r = 1) :
    (∑ s, systemWeight ν s) = 1 := by
  simp only [Fintype.sum_sum_type, systemWeight, Fintype.sum_bool, ← Finset.sum_div, hν]
  norm_num

theorem rowWeight_normalized (ν : R → ℝ) (hν : ∑ r, ν r = 1)
    (rows : R ⊕ Bool → Finset I) (hne : ∀ s, (rows s).Nonempty) :
    (∑ i, rowWeight ν rows i) = 1 := by
  have h := rowWeight_apply ν rows (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  conv_rhs => rw [← systemWeight_normalized ν hν]
  exact Finset.sum_congr rfl fun s _ =>
    div_mul_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr (hne s)).ne')

/-- Aggregate local certificates whose derivation length is at most K and
whose gadgets each contain at most K row occurrences. Each local word's
squared defect is charged at most K² times its local sum of row defects. -/
theorem combined_defect_le (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (rows : R ⊕ Bool → Finset I) (hne : ∀ s, (rows s).Nonempty)
    (K : ℝ) (hSize : ∀ s, ((rows s).card : ℝ) ≤ K)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (d : R ⊕ Bool → ℝ) (hd : ∀ s, 0 ≤ d s)
    (hlocal : ∀ s, d s ≤ K ^ 2 * ∑ i ∈ rows s, b i) :
    (∑ r, ν r * d (.inl r)) + d (.inr false) + d (.inr true) ≤
      4 * K ^ 3 * (∑ i, rowWeight ν rows i * b i) := by
  let cost (s : R ⊕ Bool) := ∑ i ∈ rows s, b i
  have hstep (s : R ⊕ Bool) :
      systemWeight ν s * d s ≤
        K ^ 3 * (systemWeight ν s / (rows s).card * cost s) := by
    have hc : 0 < ((rows s).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hne s)
    have hcs : 0 ≤ cost s := Finset.sum_nonneg fun i _ => hb i
    have hw := systemWeight_nonneg ν hν s
    calc
      _ ≤ systemWeight ν s * (K ^ 2 * cost s) := mul_le_mul_of_nonneg_left (hlocal s) hw
      _ = K ^ 2 * ((rows s).card : ℝ) *
          (systemWeight ν s / (rows s).card * cost s) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg hw hc.le) hcs)
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (hSize s) (sq_nonneg K)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (R ⊕ Bool))) fun s _ => hstep s
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 by norm_num)
  rw [← mul_assoc, ← rowWeight_apply ν rows b] at hmul
  apply le_trans _ hmul
  rw [Fintype.sum_sum_type, Fintype.sum_bool, mul_add]
  simp only [systemWeight, Finset.mul_sum]
  have hu : (0 ≤ ∑ r, ν r * d (.inl r)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hν r) (hd _)
  have hsum' : (∑ r, 4 * (ν r / 2 * d (.inl r))) = 2 * (∑ r, ν r * d (.inl r)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum']
  linarith only [hu]

section Certificates

open BaseNormalClosureCertificate BaseRestrictionGap SlofstraSixRows
open scoped Matrix.Norms.Frobenius

/-- Once the local compiler has been reduced to its finite library of
templates, the common positive width and proof-length bound is noncomputable
and can be fixed once. The algorithm does not generate the certificates. -/
theorem uniform_certificate_bound {T G J : Type}
    [Finite T] [Group G] (R : T → J → G) (w : T → G) (size : T → ℕ)
    (h : ∀ t, w t ∈ Subgroup.normalClosure (Set.range (R t))) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ t, size t ≤ K ∧ ∃ cert : List (Letter G J),
        eval (R t) cert = w t ∧ cert.length ≤ K := by
  classical
  let _ := Fintype.ofFinite T
  choose c hc using fun t => exists_certificate (R t) (h t)
  let lengths (t : T) := max (size t) (c t).length
  let K := max 1 (univ.sup lengths)
  refine ⟨K, le_max_left _ _, fun t => ?_⟩
  have ht : lengths t ≤ K :=
    (Finset.le_sup (f := lengths) (Finset.mem_univ t)).trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans ht, c t, hc t, (le_max_right _ _).trans ht⟩

/-- Apply an actual group-level normal-closure derivation to approximate
operators, and square its length-times-tolerance bound. -/
theorem squared_certificate_bound {G J n : Type}
    [Group G] [Fintype n] [DecidableEq n] (φ : G →* U n)
    (R : J → G) (cert : List (Letter G J)) (w : G) (hw : eval R cert = w)
    (K : ℕ) (hK : cert.length ≤ K) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ j, hsDistance (φ (R j)) 1 ^ 2 ≤ E) :
    hsDistance (φ w) 1 ^ 2 ≤ (K : ℝ) ^ 2 * E := by
  have hd : hsDistance (φ w) 1 ≤ (K : ℝ) * Real.sqrt E := by
    refine (hs_of_certificate φ R cert hw (Real.sqrt E)
      (fun j => Real.le_sqrt_of_sq_le (h j))).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (Real.sqrt_nonneg _)
  have hn : 0 ≤ hsDistance (φ w) 1 := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsq := (sq_le_sq₀ hn (mul_nonneg (Nat.cast_nonneg K) (Real.sqrt_nonneg E))).mpr hd
  simpa only [mul_pow, Real.sq_sqrt hE] using hsq

end Certificates

end Papers.LowTotalDegree.BCSHalting.HaltingLCSLocalSystemWeights
