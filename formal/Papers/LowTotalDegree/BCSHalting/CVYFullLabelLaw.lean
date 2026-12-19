module

public import Papers.LowTotalDegree.BCSHalting.CVYFullLabelEnergy
public import Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging
import Mathlib.Tactic

/-! The concrete generator occurrence law and the finite padded label list
for the CVY walk. The one copy reserve per label keeps the length exact. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullLabelLaw

open Finset CVYFullRelatorAveraging CVYFullLabelEnergy
open scoped BigOperators

variable {S R T : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R]

def generatorMass (words : R → List (S × Bool)) (ν : R → ℝ) (L : ℕ) (s : S) : ℝ :=
  1 / (2 * (Fintype.card S : ℝ)) +
    (∑ r, ν r * (occurrences s (words r) : ℝ)) / (2 * (L : ℝ))

def generatorLaw (words : R → List (S × Bool)) (ν : R → ℝ) (L : ℕ) (s : S) : ℝ :=
  generatorMass words ν L s +
    (1 - ∑ t, generatorMass words ν L t) / (Fintype.card S : ℝ)

theorem generator_law (words : R → List (S × Bool)) (ν : R → ℝ) (L : ℕ) (hL₀ : 0 < L)
    (hL : ∀ r, (words r).length ≤ L) (hν : ∀ r, 0 ≤ ν r) (hν₁ : ∑ r, ν r = 1) :
    (∑ s, generatorLaw words ν L s) = 1 ∧
      (∀ s, 0 ≤ generatorLaw words ν L s) ∧
      (∀ s, 1 / (2 * (Fintype.card S : ℝ)) ≤ generatorLaw words ν L s) ∧
      (∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤
        2 * (L : ℝ) * generatorLaw words ν L s) := by
  let m : ℝ := Fintype.card S
  let l : ℝ := L
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < l := Nat.cast_pos.mpr hL₀
  let c (s : S) := ∑ r, ν r * (occurrences s (words r) : ℝ)
  have hc (s : S) : 0 ≤ c s := Finset.sum_nonneg fun r _ => mul_nonneg (hν r) (by positivity)
  have hn (r : R) : (∑ s : S, (occurrences s (words r) : ℝ)) = (words r).length := by
    have he := occurrence_expansion (words r) (fun _ => (1 : ℝ))
    simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] using he.symm
  have hcsum : (∑ s, c s) ≤ l := by
    change (∑ s, ∑ r, ν r * _) ≤ _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hn]
    calc
      _ ≤ ∑ r, ν r * l := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hL r)) (hν r)
      _ = l := by rw [← Finset.sum_mul, hν₁, one_mul]
  have hConst : (∑ _ : S, 1 / (2 * m)) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change m * (1 / (2 * m)) = _
    field_simp
  have hM : (∑ t, generatorMass words ν L t) ≤ 1 := by
    change (∑ t, (1 / (2 * m) + c t / (2 * l))) ≤ _
    rw [Finset.sum_add_distrib, hConst, ← Finset.sum_div]
    have hh : (∑ s, c s) / (2 * l) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * l)).2
      linarith only [hcsum]
    linarith only [hh]
  let rest := 1 - ∑ t, generatorMass words ν L t
  have hrest : 0 ≤ rest / m := div_nonneg (sub_nonneg.mpr hM) hm.le
  have hNorm : (∑ s, generatorLaw words ν L s) = 1 := by
    change (∑ s, (generatorMass words ν L s + rest / m)) = _
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ s, generatorMass words ν L s) + m * (rest / m) = 1
    rw [show m * (rest / m) = rest by field_simp]
    unfold rest
    ring
  have hDom (s : S) : 1 / (2 * m) ≤ generatorLaw words ν L s := by
    change 1 / (2 * m) ≤ 1 / (2 * m) + c s / (2 * l) + rest / m
    exact le_add_of_nonneg_right (div_nonneg (hc s) (by positivity)) |>.trans
      (le_add_of_nonneg_right hrest)
  refine ⟨hNorm, fun s => (by positivity : 0 ≤ 1 / (2 * m)).trans (hDom s), hDom, ?_⟩
  intro s
  have hh : c s / (2 * l) ≤ generatorLaw words ν L s := by
    change c s / (2 * l) ≤ 1 / (2 * m) + c s / (2 * l) + rest / m
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hrest)
  have hh' := (div_le_iff₀ (by positivity : 0 < 2 * l)).1 hh
  simpa only [mul_comm (generatorLaw words ν L s)] using hh'

variable [Fintype T]

def quota (q : T → ℝ) (N : ℕ) (t : T) : ℕ := ⌈(N : ℝ) * q t / 4⌉₊

def coreSize (q : T → ℝ) : ℕ := ∑ t, quota q (2 * Fintype.card T) t

abbrev LabelList (q : T → ℝ) :=
  (Σ t : T, Fin (quota q (2 * Fintype.card T) t)) ⊕ Fin (2 * Fintype.card T - coreSize q)

def paddedLabel (q : T → ℝ) (t₀ : T) : LabelList q → T := Sum.elim Sigma.fst fun _ => t₀

theorem quota_sum_le (q : T → ℝ) (hq : ∀ t, 0 ≤ q t) (hq₂ : ∑ t, q t = 2) :
    coreSize q ≤ 2 * Fintype.card T := by
  let N := 2 * Fintype.card T
  have h (t : T) : (quota q N t : ℝ) ≤ (N : ℝ) * q t / 4 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by positivity) (hq t)) (by norm_num) :
      0 ≤ (N : ℝ) * q t / 4)).le
  have hh := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset T)) => h t
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hq₂,
    Finset.sum_const, Finset.card_univ] at hh
  simp only [nsmul_eq_mul, mul_one] at hh
  have hcast : (coreSize q : ℝ) ≤ (N : ℝ) := by
    change ((∑ t, quota q N t : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sum]
    push_cast [N]
    dsimp [N] at hh
    push_cast at hh
    linarith only [hh]
  exact Nat.cast_le.mp hcast

theorem labelList_card (q : T → ℝ) (hq : ∀ t, 0 ≤ q t) (hq₂ : ∑ t, q t = 2) :
    Fintype.card (LabelList q) = 2 * Fintype.card T := by
  simp only [LabelList, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.add_sub_of_le (quota_sum_le q hq hq₂)

variable [DecidableEq T]

theorem countWeight_padded (q : T → ℝ) (t₀ t : T) :
    (quota q (2 * Fintype.card T) t : ℝ) ≤ countWeight (paddedLabel q t₀) t := by
  rw [countWeight, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hCore : (∑ (s : T), ∑ _ : Fin (quota q (2 * Fintype.card T) s),
      if s = t then (1 : ℝ) else 0) = (quota q (2 * Fintype.card T) t : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change _ ≤ (∑ (s : T), ∑ _ : Fin (quota q (2 * Fintype.card T) s),
      if s = t then (1 : ℝ) else 0) +
    ∑ _ : Fin (2 * Fintype.card T - coreSize q), if t₀ = t then (1 : ℝ) else 0
  rw [hCore]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split <;> positivity)

variable [Nonempty T]

theorem labelList_dominates (q : T → ℝ) (t₀ : T) (hq : ∀ t, 0 ≤ q t)
    (hq₂ : ∑ t, q t = 2) (t : T) :
    q t ≤ (4 / (Fintype.card (LabelList q) : ℝ)) * countWeight (paddedLabel q t₀) t := by
  let N := 2 * Fintype.card T
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) Fintype.card_pos)
  rw [labelList_card q hq hq₂]
  change q t ≤ (4 / (N : ℝ)) * countWeight (paddedLabel q t₀) t
  have h := (Nat.le_ceil ((N : ℝ) * q t / 4)).trans (countWeight_padded q t₀ t)
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / (N : ℝ))
  convert h2 using 1
  field_simp

end Papers.LowTotalDegree.BCSHalting.CVYFullLabelLaw
