module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutExceptions
public import Papers.LowTotalDegree.BCSHalting.WeightedCutHilbert
public import Papers.LowTotalDegree.BCSHalting.WeightedCutSigns
import Mathlib.Tactic

/-! From a finite smoothing estimate to the exceptional set and
expanding partition, with the manuscript's constants. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
open scoped BigOperators
open Finset Cslib.BitString WeightedCutBoundary WeightedCutGlobal
open WeightedCutGreedy WeightedCutHilbert WeightedCoareaEnergy WeightedCutIteration
variable {X : Type} [Fintype X] [DecidableEq X]

private noncomputable def signedFamily (D : Finset (Finset X)) (σ : D → Bool) : X → ℝ :=
  ∑ S : D, signVal (σ S) • indicator (cutBits (S : Finset X))

omit [Fintype X] in
private theorem signedFamily_le (D : Finset (Finset X))
    (hd : (D : Set (Finset X)).Pairwise Disjoint) (σ : D → Bool) (x : X) :
    |signedFamily D σ x| ≤ 1 := by
  classical
  have he : signedFamily D σ x =
      ∑ S : D, if x ∈ (S : Finset X) then signVal (σ S) else 0 := by
    unfold signedFamily
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : x ∈ (S : Finset X) <;> simp [indicator, cutBits, h]
  rw [he]
  by_cases hx : ∃ S : D, x ∈ (S : Finset X)
  · obtain ⟨S,hS⟩ := hx
    rw [Finset.sum_eq_single S]
    · cases σ S <;> simp [hS, signVal]
    · intro T _ hTS
      have hn : (S : Finset X) ≠ (T : Finset X) :=
        fun heq => hTS (Subtype.ext heq.symm)
      simp [Finset.disjoint_left.mp (hd S.2 T.2 hn) hS]
    · simp
  · push Not at hx
    simp [hx]

set_option maxHeartbeats 3000000 in
-- The finite subtype sums use two different Hilbert-space realizations.
theorem exists_partition (w : X → X → ℝ) (μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x)
    (α κ β : ℝ) (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 ≤ β)
    (smooth : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hp : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ smooth f x)
    (hm : ∀ f : X → ℝ, ∑ x, μ x * smooth f x = ∑ x, μ x * f x)
    (hnear : ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) →
      ‖measureVector μ (f - smooth f)‖ ≤ ‖(Real.sqrt κ)⁻¹ • energyVector w f‖ + β)
    (hsmall : ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) → ‖energyVector w (smooth f)‖ ^ 2 ≤ β ^ 2) :
    ∃ (R : Finset X) (blocks : List (Finset X)) (label : X → Option (Fin blocks.length)),
      mass μ R ≤ κ * β ^ 2 / α + 36 * β ^ 2 / α ^ 2 ∧
      (∀ x, label x = none ↔ x ∈ R) ∧
      (∀ x i, label x = some i ↔ x ∈ blocks.get i) ∧
      (∀ i, Expands μ (fun F => boundary w (cutBits F)) (κ / 64) (blocks.get i)) ∧
      (∑ j, boundary w (fun x => decide (label x = j))) ≤
        2 * boundary w (cutBits R) + (32 * α / 7) * mass μ (Finset.univ \ R) := by
  classical
  let v (S : Finset X) := indicator (cutBits S)
  let A := measureVector μ ∘ₗ (LinearMap.id - smooth)
  let B := energyVector w ∘ₗ smooth
  let E := (Real.sqrt κ)⁻¹ • energyVector w
  let BadA (S : Finset X) :=
    α * mass μ S ≤ boundary w (cutBits S) ∧
      4 * (boundary w (cutBits S) / κ) < ‖A (v S)‖ ^ 2
  let BadB (S : Finset X) := α ^ 2 * mass μ S / 36 < ‖B (v S)‖ ^ 2
  have hv0 : v ∅ = 0 := by funext x; simp [v, indicator, cutBits]
  have hc0 : boundary w (cutBits (∅ : Finset X)) = 0 := by simp [boundary, cutBits]
  have hbA (S : Finset X) (h : BadA S) : S.Nonempty := by
    by_contra! he
    subst S
    simp [BadA, hv0, hc0] at h
  have hbB (S : Finset X) (h : BadB S) : S.Nonempty := by
    by_contra! he
    subst S
    simp [BadB, hv0, mass] at h
  have hE (S : Finset X) : ‖E (v S)‖ ^ 2 = boundary w (cutBits S) / κ := by
    change ‖(Real.sqrt κ)⁻¹ • energyVector w (v S)‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hκ.le,
      energyVector_norm_sq _ _ hn, energy_indicator _ hs]
    ring
  have hBudgetA (D : Finset (Finset X)) (hd : (D : Set (Finset X)).Pairwise Disjoint)
      (h : ∀ S ∈ D, BadA S) : (∑ S ∈ D, mass μ S) ≤ κ * β ^ 2 / α := by
    rw [← Finset.sum_attach]
    exact WeightedCutSigns.first_exception_budget (fun S : D => A (v S)) (fun S => E (v S))
      (fun S => boundary w (cutBits S)) (fun S => mass μ S) α κ β hα hκ hβ
      (fun S => (h S S.2).1) (fun S => hE S) (fun S => (h S S.2).2.le) (by
        intro σ
        have hh := hnear (signedFamily D σ) (signedFamily_le D hd σ)
        change ‖A (signedFamily D σ)‖ ≤ ‖E (signedFamily D σ)‖ + β at hh
        simpa only [signedFamily, map_sum, map_smul] using hh)
  have hBudgetB (D : Finset (Finset X)) (hd : (D : Set (Finset X)).Pairwise Disjoint)
      (h : ∀ S ∈ D, BadB S) : (∑ S ∈ D, mass μ S) ≤ 36 * β ^ 2 / α ^ 2 := by
    rw [← Finset.sum_attach]
    exact WeightedCutSigns.second_exception_budget (fun S : D => B (v S))
      (fun S => mass μ S) α β hα (fun S => (h S S.2).le) (by
        intro σ
        have hh := hsmall (signedFamily D σ) (signedFamily_le D hd σ)
        change ‖B (signedFamily D σ)‖ ^ 2 ≤ β ^ 2 at hh
        simpa only [signedFamily, map_sum, map_smul] using hh)
  obtain ⟨R, hR, hnot⟩ := WeightedCutExceptions.discard_two μ hμ BadA BadB hbA hbB _ _
    hBudgetA hBudgetB
  obtain ⟨blocks, label, hnone, hsome, hExp, hboundary⟩ :=
    WeightedCutReplacement.partition_of_smoothing w μ hn hμ hs hrow α κ hα.le hκ R
      (fun S => smooth (v S)) (by
        intro S hS _ hlarge
        have hdis : Disjoint S R := Finset.disjoint_left.mpr
          (fun x hx => (mem_sdiff.mp (hS hx)).2)
        obtain ⟨hnA, hnB⟩ := hnot S hdis
        have hA : ‖A (v S)‖ ^ 2 ≤ 4 * (boundary w (cutBits S) / κ) :=
          le_of_not_gt fun hh => hnA ⟨hlarge.le, hh⟩
        have hB : ‖B (v S)‖ ^ 2 ≤ α ^ 2 * mass μ S / 36 := le_of_not_gt hnB
        have hmass : ∑ x, μ x * v S x = mass μ S := by
          simp only [v, indicator, cutBits, decide_eq_true_eq, mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp
        change ‖measureVector μ (v S - smooth (v S))‖ ^ 2 ≤ _ at hA
        rw [measureVector_norm_sq _ _ hμ] at hA
        change ‖energyVector w (smooth (v S))‖ ^ 2 ≤ _ at hB
        rw [energyVector_norm_sq _ _ hn] at hB
        refine ⟨hp (v S) (fun x => by unfold v indicator; split <;> norm_num), ?_, ?_, hB⟩
        · exact (hm (v S)).trans hmass
        · simpa only [v, indicator, Pi.sub_apply, mul_div_assoc] using hA)
  exact ⟨R, blocks, label, hR, hnone, hsome, hExp, hboundary⟩

end Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
