module

public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
public import Papers.LowTotalDegree.BCSHalting.WeightedCutMinority
public import Papers.LowTotalDegree.BCSHalting.HeldRestrictedKernel
public import Papers.LowTotalDegree.BCSHalting.WeightedCutIteration
public import Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
import Mathlib.Tactic

/-! Weighted comparison of almost fixed signs with unions of a labeled expanding partition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedPartitionFixed

open Finset Filter WeightedCutBoundary WeightedCutMinority
open WeightedCutGreedy WeightedCutIteration WeightedCoareaEnergy WeightedCutGlobal
open scoped Topology

variable {X J : Type} [Fintype X] [DecidableEq J]

def fiber (label : X → J) (j : J) : Finset X := univ.filter fun x => label x = j

def minoritySet (label : X → J) (s : X → Bool) (orient : J → Bool) (j : J) : Finset X :=
  univ.filter fun x => minority label s orient j x = true

theorem minoritySet_subset (label : X → J) (s : X → Bool) (orient : J → Bool) (j : J) :
    minoritySet label s orient j ⊆ fiber label j := by
  intro x hx
  have h := (mem_filter.mp hx).2
  simp only [minority, Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_filter.mpr ⟨mem_univ _, h.1⟩

theorem cutBits_minoritySet [DecidableEq X] (label : X → J) (s : X → Bool)
    (orient : J → Bool) (j : J) :
    cutBits (minoritySet label s orient j) = minority label s orient j := by
  funext x
  simp [cutBits, minoritySet]

theorem minoritySet_mass (μ : X → ℝ) (label : X → J) (s : X → Bool) (orient : J → Bool) (j : J) :
    mass μ (minoritySet label s orient j) = cutMass μ (minority label s orient j) := by
  simp [minoritySet, mass, cutMass, sum_filter]

theorem minority_split (μ : X → ℝ) (label : X → J) (s : X → Bool) (j : J) :
    (cutMass μ (minority label s (fun _ => true) j) +
      cutMass μ (minority label s (fun _ => false) j)) = mass μ (fiber label j) := by
  unfold cutMass mass fiber
  rw [← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : label x = j <;> cases hs : s x <;> simp [minority, h, hs]

def minorityOrientation (μ : X → ℝ) (label : X → J) (s : X → Bool) : J → Bool :=
  fun j => decide (cutMass μ (minority label s (fun _ => true) j) ≤ mass μ (fiber label j) / 2)

theorem chosen_minority_le (μ : X → ℝ) (label : X → J) (s : X → Bool) (j : J) :
    cutMass μ (minority label s (minorityOrientation μ label s) j) ≤
      mass μ (fiber label j) / 2 := by
  let A := cutMass μ (minority label s (fun _ => true) j)
  let M := mass μ (fiber label j)
  have h := minority_split μ label s j
  change A + cutMass μ (minority label s (fun _ => false) j) = M at h
  by_cases he : A ≤ M / 2
  · have ho : minorityOrientation μ label s j = true := decide_eq_true he
    have hh : minority label s (minorityOrientation μ label s) j =
        minority label s (fun _ => true) j := by
      funext x
      simp only [minority, ho]
    rw [hh]
    exact he
  · have ho : minorityOrientation μ label s j = false := decide_eq_false he
    have hh : minority label s (minorityOrientation μ label s) j =
        minority label s (fun _ => false) j := by
      funext x
      simp only [minority, ho]
    rw [hh]
    linarith

variable [Fintype J]

/-- The manuscript's minority-mass estimate for every cut, before taking any limit. -/
theorem approximate_by_union [DecidableEq X] (w : X → X → ℝ) (μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (hμ : ∀ x, 0 ≤ μ x)
    (label : X → J) (s : X → Bool) (exceptional : J) (c : ℝ) (hc : 0 < c)
    (hExpand : ∀ j ≠ exceptional, Expands μ (fun A => boundary w (cutBits A)) c (fiber label j)) :
    ∃ b : J → Bool, (∑ x, if s x ≠ b (label x) then μ x else 0) ≤
      mass μ (fiber label exceptional) +
        (boundary w s + ∑ j, boundary w (fun x => decide (label x = j))) / c := by
  let o := minorityOrientation μ label s
  refine ⟨fun j => !(o j), union_approximation w hn hs μ label s o exceptional c
    (mass μ (fiber label exceptional)) hc ?_ ?_⟩
  · rw [← minoritySet_mass]
    exact sum_le_sum_of_subset_of_nonneg (minoritySet_subset label s o exceptional)
      (fun x _ _ => hμ x)
  · intro j hj
    rw [← minoritySet_mass, ← cutBits_minoritySet]
    have hm := chosen_minority_le μ label s j
    rw [← minoritySet_mass] at hm
    by_cases hpos : 0 < mass μ (minoritySet label s o j)
    · exact hExpand j hj _ (minoritySet_subset label s o j) hpos hm
    · have hzero : mass μ (minoritySet label s o j) = 0 :=
        le_antisymm (le_of_not_gt hpos) (sum_nonneg fun x _ => hμ x)
      rw [hzero, mul_zero]
      exact sum_nonneg fun x _ => sum_nonneg fun y _ => ite_nonneg (hn x y) le_rfl

/-- Bounded block-constant functions have energy no larger than twice the total directed
boundary of their blocks. -/
theorem blockConstant_energy (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (label : X → J) (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    energy w (f ∘ label) ≤ 2 * ∑ j, boundary w (fun x => decide (label x = j)) := by
  unfold energy
  rw [sum_boundaries_eq]
  have hxy (x y : X) : w x y * (f (label x) - f (label y)) ^ 2 ≤
      4 * (if label x ≠ label y then w x y else 0) := by
    by_cases h : label x = label y
    · simp [h]
    · rw [ite_eq_left h, mul_comm (4 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (hn x y)
      have ha : |f (label x) - f (label y)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hf (label x), hf (label y)])
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h := sum_le_sum fun x (_ : x ∈ univ) =>
    sum_le_sum fun y (_ : y ∈ univ) => hxy x y
  simp only [← mul_sum] at h
  change (∑ x, ∑ y, w x y * (f (label x) - f (label y)) ^ 2) / 2 ≤ _
  linarith only [h]


section Held

open WeightedAlmostErgodic HeldRestrictedKernel

/-- For a selected expanding block of positive mass, replacing exits by holding gives
the same finite variance bound with exactly its outward relative boundary as slack. -/
theorem held_variance [DecidableEq X] (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool)
    (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hrow : ∀ x, ∑ y, w x y = μ x) (hB : 0 < WeightedAlmostErgodic.cutMass μ B)
    {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hex : ∀ t : X → Bool, (∀ x, t x = true → B x = true) →
      0 < WeightedAlmostErgodic.cutMass μ t →
      WeightedAlmostErgodic.cutMass μ t ≤ WeightedAlmostErgodic.cutMass μ B / 2 →
      c * WeightedAlmostErgodic.cutMass μ t ≤ boundary w t) :
    c * variance (restrMass μ B) f ≤ Real.sqrt (2 * energy (heldWeight μ w B) f) +
      4 * (boundary w B / WeightedAlmostErgodic.cutMass μ B) :=
  variance_small (restrMass μ B) (heldWeight μ w B) (restrMass_nonneg μ B hμ hB)
    (restrMass_sum μ B hB) (heldWeight_nonneg μ w B hw hB) (heldWeight_symm μ w B hs)
    (heldWeight_rows μ w B hrow) f hf hc (fun s => held_expansion μ w B s hμ hw hs hB hex)

end Held


section Limits

variable {X₀ J₀ : ℕ → Type} [∀ i, Fintype (X₀ i)] [∀ i, DecidableEq (X₀ i)]
  [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]

/-- Any asymptotically invariant sign is a union of blocks modulo vanishing weighted mismatch. -/
theorem tendsto_union_of_small_boundary (l : Filter ℕ)
    (w : ∀ i, X₀ i → X₀ i → ℝ) (μ : ∀ i, X₀ i → ℝ) (label : ∀ i, X₀ i → J₀ i)
    (hn : ∀ i x y, 0 ≤ w i x y) (hs : ∀ i x y, w i x y = w i y x) (hμ : ∀ i x, 0 ≤ μ i x)
    (e : ∀ i, J₀ i) (c : ℝ) (hc : 0 < c)
    (hExpand : ∀ i j, j ≠ e i →
      Expands (μ i) (fun A => boundary (w i) (cutBits A)) c (fiber (label i) j))
    (he : Tendsto (fun i => mass (μ i) (fiber (label i) (e i))) l (𝓝 0))
    (hBlocks : Tendsto (fun i => ∑ j, boundary (w i) (fun x => decide (label i x = j))) l (𝓝 0))
    (s : ∀ i, X₀ i → Bool) (hsZero : Tendsto (fun i => boundary (w i) (s i)) l (𝓝 0)) :
    ∃ b : ∀ i, J₀ i → Bool, Tendsto
      (fun i => ∑ x, if s i x ≠ b i (label i x) then μ i x else 0) l (𝓝 0) := by
  choose b hb using fun i =>
    approximate_by_union (w i) (μ i) (hn i) (hs i) (hμ i) (label i) (s i) (e i) c hc (hExpand i)
  refine ⟨b, ?_⟩
  have hUp := he.add ((hsZero.add hBlocks).div_const c)
  simp only [add_zero, zero_div] at hUp
  exact tendsto_const_nhds.squeeze hUp
    (fun i => sum_nonneg fun x _ => ite_nonneg (hμ i x) le_rfl) hb

omit [(i : ℕ) → DecidableEq (X₀ i)] in
/-- Every bounded block-constant sequence has vanishing energy as the partition boundary
vanishes. -/
theorem tendsto_blockConstant_energy (l : Filter ℕ)
    (w : ∀ i, X₀ i → X₀ i → ℝ) (label : ∀ i, X₀ i → J₀ i)
    (hn : ∀ i x y, 0 ≤ w i x y)
    (hBlocks : Tendsto (fun i => ∑ j, boundary (w i) (fun x => decide (label i x = j))) l (𝓝 0))
    (f : ∀ i, J₀ i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    Tendsto (fun i => energy (w i) (f i ∘ label i)) l (𝓝 0) := by
  have hUp := hBlocks.const_mul 2
  simp only [mul_zero] at hUp
  exact tendsto_const_nhds.squeeze hUp (fun i => energy_nonneg (w i) _ (hn i))
    (fun i => blockConstant_energy (w i) (hn i) (label i) (f i) (hf i))


open WeightedAlmostErgodic HeldRestrictedKernel

/-- An almost invariant bounded function on selected positive-mass held blocks
is asymptotically constant when their relative outward boundaries vanish. -/
theorem tendsto_held_variance (l : Filter ℕ) (μ : ∀ i, X₀ i → ℝ)
    (w : ∀ i, X₀ i → X₀ i → ℝ) (B : ∀ i, X₀ i → Bool)
    (hμ : ∀ i x, 0 ≤ μ i x) (hw : ∀ i x y, 0 ≤ w i x y) (hs : ∀ i x y, w i x y = w i y x)
    (hrow : ∀ i x, ∑ y, w i x y = μ i x)
    (hB : ∀ i, 0 < WeightedAlmostErgodic.cutMass (μ i) (B i)) {c : ℝ} (hc : 0 < c)
    (f : ∀ i, X₀ i → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hex : ∀ i (t : X₀ i → Bool), (∀ x, t x = true → B i x = true) →
      0 < WeightedAlmostErgodic.cutMass (μ i) t →
      WeightedAlmostErgodic.cutMass (μ i) t ≤ WeightedAlmostErgodic.cutMass (μ i) (B i) / 2 →
      c * WeightedAlmostErgodic.cutMass (μ i) t ≤ boundary (w i) t)
    (hE : Tendsto (fun i => energy (heldWeight (μ i) (w i) (B i)) (f i)) l (𝓝 0))
    (hOut : Tendsto (fun i => boundary (w i) (B i) / WeightedAlmostErgodic.cutMass (μ i) (B i))
      l (𝓝 0)) :
    Tendsto (fun i => variance (restrMass (μ i) (B i)) (f i)) l (𝓝 0) := by
  have hTop := (((hE.const_mul 2).sqrt).add (hOut.const_mul 4)).div_const c
  simp only [mul_zero, Real.sqrt_zero, add_zero, zero_div] at hTop
  apply tendsto_const_nhds.squeeze hTop
  · intro i
    unfold variance
    exact sum_nonneg fun x _ => mul_nonneg
      (restrMass_nonneg (μ i) (B i) (hμ i) (hB i) x) (sq_nonneg _)
  · intro i
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact held_variance (μ i) (w i) (B i) (hμ i) (hw i) (hs i) (hrow i) (hB i)
      hc.le (f i) (hf i) (hex i)

end Limits

end Papers.LowTotalDegree.BCSHalting.WeightedPartitionFixed
