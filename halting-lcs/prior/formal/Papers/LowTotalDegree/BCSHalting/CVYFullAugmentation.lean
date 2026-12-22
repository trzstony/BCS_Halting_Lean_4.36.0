module

public import Papers.LowTotalDegree.BCSHalting.CVYFullCoefficientOne
public import Papers.LowTotalDegree.BCSHalting.CVYFullBinaryBridge
import Mathlib.Tactic

/-! The CVY enlargement is a law on actual nonempty signed words. Its
full-support law preserves all models of the old presentation and has
an explicit polynomial cardinality and logarithmic length bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullAugmentation

open Matrix Finset Cslib CVYFullWordWalk CVYFullRetainedScore CVYFullLabelLaw
open CVYFullCoefficientOne CVYFullTerminalSupport CVYFullSpectralAmbientSlice
open CVYFullRelatorAveraging CVYFullCutScoreAverage CVYFullBinaryBridge CVYFullLabelEnergy
open scoped Matrix.Norms.Frobenius BigOperators

variable {S R F : Type} [Fintype S] [Nonempty S] [Fintype R]
local notation "m" => (Fintype.card S : ℝ)
local notation "mN" => Fintype.card S
local notation "rN" => Fintype.card R

theorem actual_rotator_count (C₁ : ℝ) (L : ℕ) (I : Type) [Fintype I] :
    Fintype.card I * (32 * 120) ^ (2 * CVY.terminalDepth (scale C₁ L) mN) ≤
      Fintype.card I * (16 * mN) ^ (24 * scale C₁ L) := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2 ^ 12) ^ (2 * CVY.terminalDepth (scale C₁ L) mN) :=
      Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ 24) ^ CVY.terminalDepth (scale C₁ L) mN := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := CVY.terminal_port_count_bound 24 (scale C₁ L) mN Fintype.card_pos

theorem scale_depth_pos (C₁ : ℝ) (hC : 0 ≤ C₁) (L : ℕ) :
    0 < CVY.terminalDepth (scale C₁ L) mN := by
  have hB := recurrence_coefficient_ge_two C₁ L (1 / 360000) hC (by norm_num)
  have hScale := Nat.le_ceil (2 * recurrenceCoefficient C₁ L (1 / 360000))
  have hs : 0 < (scale C₁ L : ℝ) := lt_of_lt_of_le (by linarith only [hB]) hScale
  have hm : 0 < mN := Fintype.card_pos
  exact Nat.mul_pos (Nat.cast_pos.mp hs) (Nat.clog_pos (by decide) (by omega))

structure EnlargedLaw [Ring F] (gen : S → F) (words : R → Word S) (C₁ : ℝ) (L : ℕ) where
  support : Finset (Word S)
  weight : Word S → ℝ
  full : ∀ w ∈ support, 0 < weight w
  total : (∑ w ∈ support, weight w) = 1
  cardinality : support.card ≤ mN + 2 * (mN + rN) * (16 * mN) ^ (24 * scale C₁ L)
  length : ∀ w ∈ support, w.length ≤ max 2 (4 * L * CVY.terminalDepth (scale C₁ L) mN)
  retains : ∀ r, words r ∈ support
  same_models : ∀ (H : Type) [Group H] (f : S → H),
    (∀ r, eval f (words r) = 1) ↔ ∀ w ∈ support, eval f w = 1
  coefficient_one : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
      (U : S → unitary (Matrix n n ℂ)),
    ∃ π : Multiplicative F →* unitary (Matrix n n ℂ),
      (∑ s, normSq ((U s : Matrix n n ℂ) - (π (Multiplicative.ofAdd (gen s)) : Matrix n n ℂ))) / m ≤
        ∑ w ∈ support, weight w *
          normSq ((eval (A := unitary (Matrix n n ℂ)) U w : Matrix n n ℂ) - 1)

set_option maxHeartbeats 1500000 in
-- Choose the concrete capped-multiplicity rotator and the terminal law before any matrix input.
theorem enlarge [Field F] [Algebra (ZMod 2) F] [Finite F] [CharP F 2]
    (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0) (words : R → Word S) (ν : R → ℝ)
    (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1) (hwords : ∀ r, words r ≠ [])
    (hsquare : ∀ s, ∃ r, words r = square s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (L : ℕ) (hL : 0 < L) (hLen : ∀ r, (words r).length ≤ L)
    (hBase : BaseBound gen words ν C₁) : Nonempty (EnlargedLaw gen words C₁ L) := by
  classical
  let μ := generatorLaw words ν L
  obtain ⟨hμ₁, hμ, hUn, hOcc⟩ := generator_law words ν L hL hLen (fun r => (hν r).le) hν₁
  let q : S ⊕ R → ℝ := Sum.elim μ ν
  have hq (t : S ⊕ R) : 0 ≤ q t := by cases t with
    | inl s => exact hμ s
    | inr r => exact (hν r).le
  have hq₂ : ∑ t, q t = 2 := by
    rw [Fintype.sum_sum_type]
    have hUm : ∑ s, μ s = 1 := hμ₁
    simp only [q, Sum.elim_inl, Sum.elim_inr, hUm, hν₁]
    norm_num
  let s₀ := Classical.choice (inferInstance : Nonempty S)
  let I : Type := LabelList q
  let label := paddedLabel q (.inl s₀)
  have hIcard : Fintype.card I = 2 * (mN + rN) := by
    change Fintype.card (LabelList q) = _
    rw [labelList_card q hq hq₂, Fintype.card_sum]
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by rw [hIcard]; positivity)
  let G := RotationMap.expander I
  let g : ℝ := 1 / 360000
  let j := CVY.terminalDepth (scale C₁ L) mN
  let p := mixProbability (S := S)
  let fs := terminalSupport G label words s₀ j
  let w := wordMass G label words s₀ p j
  have hW (t : S ⊕ R) : t.elim μ ν ≤ (4 / (Fintype.card I : ℝ)) * countWeight label t :=
    labelList_dominates q (.inl s₀) hq hq₂ t
  have hUnif (s : S) : 1 / m ≤ 2 * μ s := by
    have h := mul_le_mul_of_nonneg_left (hUn s) (show (0 : ℝ) ≤ 2 by norm_num)
    have he : 2 * (1 / (2 * m)) = 1 / m := by field_simp
    simpa only [he] using h
  have hp₀ : 0 < p := by dsimp [p, mixProbability]; positivity
  have hp₁ : p < 1 := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Fintype.card_pos (α := S))
    have h : (1 : ℝ) / (2 * m) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    change 2 * (1 / (2 * m)) / 3 < 1
    linarith only [h]
  have hDepth : 0 < j := scale_depth_pos C₁ hC L
  have hOld (r : R) : words r ∈ fs := by
    have hCq : 0 < (quota q (2 * Fintype.card (S ⊕ R)) (.inr r) : ℝ) := by
      have h := Nat.le_ceil (((2 * Fintype.card (S ⊕ R) : ℕ) : ℝ) * ν r / 4)
      exact lt_of_lt_of_le (div_pos (mul_pos (by positivity) (hν r)) (by norm_num)) h
    let i : I := .inl ⟨.inr r, ⟨0, Nat.cast_pos.mp hCq⟩⟩
    have hi : label i = .inr r := rfl
    match hj : j with
    | 0 => exact (by omega : False).elim
    | d + 1 =>
      change words r ∈ terminalSupport G label words s₀ j
      rw [hj]
      exact old_relator_in_support G label words s₀ 0 d r i hi (hwords r)
  refine ⟨⟨fs, w, wordMass_pos G label words s₀ p hp₀ hp₁ j,
    wordMass_probability G label words s₀ p j, ?_, support_length G label words s₀ j L hL hLen,
    hOld, ?_, ?_⟩⟩
  · have h := support_card G label words s₀ j
    simp only [Fintype.card_fin] at h
    have hCsum := actual_rotator_count (S := S) C₁ L I
    calc
      _ ≤ mN + Fintype.card I * (32 * 120) ^ (2 * j) := h
      _ ≤ mN + Fintype.card I * (16 * mN) ^ (24 * scale C₁ L) := Nat.add_le_add_left hCsum mN
      _ = _ := by rw [hIcard]
  · intro H inst f
    constructor
    · intro hOldRel w hw
      have hs (s : S) : f s * f s = 1 := by
        obtain ⟨r, hr⟩ := hsquare s
        have hh := hOldRel r
        rw [hr] at hh
        change f s * (f s * 1) = 1 at hh
        simpa only [mul_one] using hh
      exact support_trivial f G label words s₀ hs hOldRel j w hw
    · exact fun hh r => hh _ (hOld r)
  · intro n inst₁ inst₂ inst₃ U
    exact coefficient_one_of_walk gen hgen U G label words μ ν hμ hμ₁ (fun r => (hν r).le) hW
      L hLen hUnif hOcc C₁ hC hBase g (by norm_num) (RotationMap.spectralExpansion_expander_le I)
      (scale C₁ L) (Nat.le_ceil _) s₀


/-- Relabel only the binary-vector coordinates, keeping every relator and
its original-space error distribution exactly the same. -/
def transport_law {B : Type} [Ring B] [Ring F] (e : B ≃+ F)
    (gen : S → B) (words : R → Word S) (C₁ : ℝ) (L : ℕ)
    (law : EnlargedLaw (e ∘ gen) words C₁ L) : EnlargedLaw gen words C₁ L where
  support := law.support
  weight := law.weight
  full := law.full
  total := law.total
  cardinality := law.cardinality
  length := law.length
  retains := law.retains
  same_models := law.same_models
  coefficient_one := by
    intro n inst₁ inst₂ inst₃ U
    obtain ⟨π, hp⟩ := law.coefficient_one n U
    refine ⟨π.comp (groupCoordinates e).toMonoidHom, ?_⟩
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, groupCoordinates_apply,
      Function.comp_apply] using hp

theorem enlarge_binary (k : ℕ) (hk : 0 < k)
    (gen : S ↪ Binary k) (hgen : ∀ s, gen s ≠ 0) (words : R → Word S) (ν : R → ℝ)
    (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1) (hwords : ∀ r, words r ≠ [])
    (hsquare : ∀ s, ∃ r, words r = square s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (L : ℕ) (hL : 0 < L) (hLen : ∀ r, (words r).length ≤ L)
    (hBase : BaseBound gen words ν C₁) : Nonempty (EnlargedLaw gen words C₁ L) := by
  let e := (fieldCoordinates k hk).toAddEquiv
  let f := gen.trans e.toEquiv.toEmbedding
  have hf (s : S) : f s ≠ 0 := by
    intro hh
    change e (gen s) = 0 at hh
    exact hgen s (e.injective (hh.trans (map_zero e).symm))
  obtain ⟨law⟩ := enlarge f hf words ν hν hν₁ hwords hsquare C₁ hC L hL hLen
    (baseBound_transport e gen words ν C₁ hBase)
  exact ⟨transport_law e gen words C₁ L law⟩

end Papers.LowTotalDegree.BCSHalting.CVYFullAugmentation
