module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantIteration
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRound
public import Papers.LowTotalDegree.BCSHalting.TracialBLRCorrectionSeparation
import Mathlib.Tactic

/-! The manuscript's standalone spatial p.m.p. correction theorem:
original generator maximum, original reference defect, rank-only constant,
and sharp invariant-input factor three. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCorrection

open MeasureTheory Filter Set HilbertSubgroupProjection
open ProbabilityBLRAngle ProbabilityBLRErgodicity ProbabilityBLRCodeSeparation
open ProbabilityBLRReferenceOrbit ProbabilityBLRInvariantSigma ProbabilityBLRInvariantStep
open ProbabilityBLRInvariantIteration ProbabilityBLRRound ProbabilityBLRSignCompleteness
open TracialBLRCorrectionSeparation (first second first_ne_zero second_ne_zero
  first_add_second_ne_zero first_second_independent first_ne_second)
open TracialPOneSignRounding EJPOneProjection EJPrecisionBounds
open BinaryBLRRows BinarySpanAngle BinaryCoordinateStabilizer
open scoped symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (n : ℕ) (u : CoordGroup n →* Equiv.Perm X)
variable (hu : ∀ g, MeasurePreserving (u g) μ μ)
local notation "U" => koopman μ u hu
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)

/-- The original BLR pair defect. -/
def rho (A : Set X) : ℝ := defect μ u (first_ne_zero n) A (second n)

/-- The actual invariant-reference code predicate. -/
def IsCodeword (A : Set X) : Prop :=
  MeasurableSet[invariantSigma μ u (stab (line (first n)))] A ∧
    ∀ a b, orbit u (first_ne_zero n) A (a+b) =ᵐ[μ]
      orbit u (first_ne_zero n) A a ∆ orbit u (first_ne_zero n) A b

omit [IsProbabilityMeasure μ] in
private theorem constant_codeword : IsCodeword μ n u ∅ := by
  refine ⟨@MeasurableSet.empty X (invariantSigma μ u (stab (line (first n)))), ?_⟩
  have he (a : Fin (n + 4) → ZMod 2) : orbit u (first_ne_zero n) ∅ a = ∅ := by
    by_cases h : a = 0 <;> simp [orbit, h, actEvent]
  intro a b
  rw [he, he, he, symmDiff_self]
  rfl

omit [IsProbabilityMeasure μ] in
theorem meas_invariant_of_ae (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    {A R : Set X} (hA : MeasurableSet A)
    (hR : MeasurableSet[invariantSigma μ u (stab (line (first n)))] R)
    (he : A =ᵐ[μ] R) : MeasurableSet[invariantSigma μ u (stab (line (first n)))] A := by
  refine ⟨hA, fun g hg => ?_⟩
  exact ((hu g).quasiMeasurePreserving.preimage_ae_eq he).trans ((hR.2 g hg).trans he.symm)

theorem round_reference (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ R, MeasurableSet[invariantSigma μ u (stab (line (first n)))] R ∧
      μ.real (A ∆ R) ≤ 4 * (pOneFactor n : ℝ) ^ 2 * eta μ n u A := by
  rw [first, line_fixColumn]
  exact round_column μ n u hu hA

/-- The stated invariant-input correction, phrased exactly by η=0 rather
than imposing a separate invariant-sign premise. -/
theorem sharp_correction (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) (hErg : EventErgodic μ u)
    {A : Set X} (hA : MeasurableSet A) (hη : eta μ n u A = 0) (hρ : rho μ n u A ≤ 1 / 100) :
    ∃ C, IsCodeword μ n u C ∧ μ.real (A ∆ C) ≤ 3 * rho μ n u A := by
  obtain ⟨R, hR, hd⟩ := round_reference μ n u hu hA
  rw [hη, mul_zero] at hd
  have hz : μ.real (A ∆ R) = 0 := le_antisymm hd measureReal_nonneg
  have he : A =ᵐ[μ] R := measure_symmDiff_eq_zero_iff.mp ((measureReal_eq_zero_iff).mp hz)
  have hInv := meas_invariant_of_ae μ n u hu hA hR he
  obtain ⟨C, hC, hAdd, hNear⟩ := invariant_correction μ u hu
    (by simpa only [Fintype.card_fin] using hr) (fixed_eq_constants μ u hu hErg)
    (first_ne_zero n) (second_ne_zero n) (first_add_second_ne_zero n)
    (first_second_independent n) hInv hρ
  exact ⟨C, ⟨hC, hAdd⟩, hNear⟩

/-- The rounding argument accepts any original defect whose value agrees
on invariant inputs and whose three slots cost at most three Hamming errors. -/
theorem correction_with_defect (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) (hErg : EventErgodic μ u)
    {A : Set X} (hA : MeasurableSet A) (q : ℝ) (hq : 0 ≤ q)
    (hMove : ∀ R, MeasurableSet[invariantSigma μ u (stab (line (first n)))] R →
      rho μ n u R ≤ q + 3 * μ.real (A ∆ R)) :
    ∃ C, IsCodeword μ n u C ∧ μ.real (A ∆ C) ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta μ n u A + q) := by
  obtain ⟨R, hR, hd⟩ := round_reference μ n u hu hA
  have hLip := hMove R hR
  have hη := eta_nonneg μ n u A
  have hFinal (C : Set X)
      (hBound : μ.real (A ∆ C) ≤ 100 * q + 301 * μ.real (A ∆ R)) :
      μ.real (A ∆ C) ≤
        (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta μ n u A + q) := by
    nlinarith only [hBound, hd, hη, hq, mul_nonneg (sq_nonneg (pOneFactor n : ℝ)) hq]
  by_cases hSmall : rho μ n u R ≤ 1 / 100
  · obtain ⟨C, hC, hAdd, hNear⟩ := invariant_correction μ u hu
      (by simpa only [Fintype.card_fin] using hr) (fixed_eq_constants μ u hu hErg)
      (first_ne_zero n) (second_ne_zero n) (first_add_second_ne_zero n)
      (first_second_independent n) hR hSmall
    change μ.real (R ∆ C) ≤ 3 * rho μ n u R at hNear
    have hTriangle := measureReal_symmDiff_le (μ := μ) (s := A) (t := R) C
    have hDist : 0 ≤ μ.real (A ∆ R) := measureReal_nonneg
    exact ⟨C, ⟨hC, hAdd⟩, hFinal C (by linarith only [hTriangle, hNear, hLip, hDist, hq])⟩
  · have hTriangle := measureReal_symmDiff_le (μ := μ) (s := A) (t := R) (∅ : Set X)
    have hOne : μ.real (R ∆ (∅ : Set X)) ≤ 1 := measureReal_le_one
    have hSmall' : 1 / 100 < rho μ n u R := lt_of_not_ge hSmall
    exact ⟨∅, constant_codeword μ n u, hFinal ∅
      (by linarith only [hTriangle, hOne, hSmall', hLip])⟩

/-- The manuscript's arbitrary-sign conclusion for the internally selected orbit. -/
theorem correction (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) (hErg : EventErgodic μ u)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ C, IsCodeword μ n u C ∧ μ.real (A ∆ C) ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta μ n u A + rho μ n u A) := by
  refine correction_with_defect μ n u hu hr hErg hA _ measureReal_nonneg (fun R hR => ?_)
  exact defect_lipschitz μ u hu (first_ne_zero n) (second n)
    (⟨A, hA⟩ : Events μ) ⟨R, invariantSigma_le μ u _ _ hR⟩

/-- All three §7 conclusions on an arbitrary spatial ergodic p.m.p. action,
with the ordinary event definition of ergodicity. -/
theorem correction_and_separation (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) (hErg : EventErgodic μ u) :
    (∀ A B : Set X, IsCodeword μ n u A → IsCodeword μ n u B → (¬ A =ᵐ[μ] B) →
      1 / 2 - 1 / 10000 ≤ μ.real (A ∆ B) ∧ μ.real (A ∆ B) ≤ 1 / 2 + 1 / 10000) ∧
    (∀ A : Set X, MeasurableSet A → ∃ C, IsCodeword μ n u C ∧ μ.real (A ∆ C) ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta μ n u A + rho μ n u A)) ∧
    (∀ A : Set X, MeasurableSet A → eta μ n u A = 0 → rho μ n u A ≤ 1 / 100 →
      ∃ C, IsCodeword μ n u C ∧ μ.real (A ∆ C) ≤ 3 * rho μ n u A) := by
  refine ⟨?_, fun A hA => correction μ n u hu hr hErg hA,
    fun A hA hη hρ => sharp_correction μ n u hu hr hErg hA hη hρ⟩
  intro A B hA hB hne
  exact event_ergodic_codewords_separated μ u hu hErg (first_ne_zero n) (second_ne_zero n)
    (first_ne_second n) (first_add_second_ne_zero n) (by simpa only [Fintype.card_fin] using hr)
    A B (invariantSigma_le μ u _ _ hA.1) (invariantSigma_le μ u _ _ hB.1)
    (fun g hg => hA.1.2 _ ((stab _).inv_mem hg))
    (fun g hg => hB.1.2 _ ((stab _).inv_mem hg)) hA.2 hB.2 hne

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCorrection
