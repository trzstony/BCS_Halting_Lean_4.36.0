module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCorrection
import Mathlib.Tactic

/-! The literal §7 correction and separation theorem for arbitrary normalized
matrix choices, with identity transport of the original sign at the reference. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRManuscript

open MeasureTheory Filter Set
open ProbabilityBLRErgodicity ProbabilityBLRCodeSeparation ProbabilityBLRReferenceOrbit
open ProbabilityBLRInvariantSigma ProbabilityBLRInvariantIteration ProbabilityBLRRound
open ProbabilityBLRCorrection ProbabilityBLRSignCompleteness
open TracialBLRCorrectionSeparation (first second first_ne_zero second_ne_zero
  first_add_second_ne_zero)
open TracialPOneSignRounding EJPOneProjection EJPrecisionBounds
open BinaryCoordinateStabilizer BinaryBLRRows BinarySpanAngle
open CorrectedCodeMatrixAction BinarySpanTransport BinaryLinearElementary
open scoped symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (n : ℕ) (u : CoordGroup n →* Equiv.Perm X)
local notation "V" => Fin (n + 4) → ZMod 2
local notation "M₂" => (Matrix (Fin (n + 4)) (Fin (n + 4)) (ZMod 2))ˣ
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "λmat" => binaryGL (A := MatrixMachineWitness.A)

/-- The prescribed transports of the manuscript, including identity at the reference. -/
structure Transports where
  mat : V → M₂
  map_reference : ∀ a : V, a ≠ 0 → linearOfUnit (mat a) (first n) = a
  at_reference : mat (first n) = 1

/-- Such transports always exist, with the reference choice forced to identity. -/
def Transports.canonical : Transports n where
  mat a := if a = first n then 1 else
    if ha : a = 0 then 1 else TracialBinaryOrbit.columnMatrix (first_ne_zero n) a ha
  map_reference a ha := by
    by_cases h : a = first n
    · subst a
      simp [linearOfUnit_one]
    · simpa only [ite_eq_right h, dite_eq_right ha] using
        TracialBinaryOrbit.columnMatrix_spec (first_ne_zero n) a ha
  at_reference := by simp

variable (T : Transports n)

/-- The literal orbit extension, assigning the positive sign at zero. -/
def extension (A : Set X) (a : V) : Set X :=
  if a = 0 then ∅ else actEvent u (λmat (T.mat a)) A

omit [MeasurableSpace X] in
theorem extension_reference (A : Set X) : extension n u T A (first n) = A := by
  simp [extension, first_ne_zero, T.at_reference, actEvent, Equiv.Perm.one_def]

/-- The literal independent-pair defect with the originally specified column transports. -/
def rhoUsing (A : Set X) : ℝ :=
  μ.real ((extension n u T A (first n) ∆ extension n u T A (second n)) ∆
    extension n u T A (first n + second n))

/-- Codeword conditions for the prescribed transports. -/
def IsCodewordUsing (A : Set X) : Prop :=
  MeasurableSet[invariantSigma μ u (stab (line (first n)))] A ∧
    ∀ a b : V, extension n u T A (a+b) =ᵐ[μ] extension n u T A a ∆ extension n u T A b

omit [IsProbabilityMeasure μ] in
private theorem extension_ae_orbit (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    {A : Set X} (hA : MeasurableSet[invariantSigma μ u (stab (line (first n)))] A) (a : V) :
    extension n u T A a =ᵐ[μ] orbit u (first_ne_zero n) A a := by
  by_cases ha : a = 0
  · simp [extension, orbit, ha]
  · rw [extension, ite_eq_right ha]
    exact (orbit_of_transport μ u hu (first_ne_zero n) A
      (fun g hg => hA.2 _ ((stab _).inv_mem hg)) (T.mat a) (T.map_reference a ha)).symm

omit [IsProbabilityMeasure μ] in
theorem rhoUsing_eq (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ) {A : Set X}
    (hA : MeasurableSet[invariantSigma μ u (stab (line (first n)))] A) :
    rhoUsing μ n u T A = rho μ n u A := by
  exact congrArg ENNReal.toReal (measure_congr
    (((extension_ae_orbit μ n u T hu hA _).symmDiff
      (extension_ae_orbit μ n u T hu hA _)).symmDiff (extension_ae_orbit μ n u T hu hA _)))

omit [IsProbabilityMeasure μ] in
theorem codewordUsing_iff (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ) {A : Set X} :
    IsCodewordUsing μ n u T A ↔ IsCodeword μ n u A := by
  constructor
  · rintro ⟨hA, hCode⟩
    refine ⟨hA, fun a b => ?_⟩
    have he := extension_ae_orbit μ n u T hu hA
    exact (he (a+b)).symm.trans ((hCode a b).trans ((he a).symmDiff (he b)))
  · rintro ⟨hA, hCode⟩
    refine ⟨hA, fun a b => ?_⟩
    have he := extension_ae_orbit μ n u T hu hA
    exact (he (a+b)).trans ((hCode a b).trans (((he a).symmDiff (he b)).symm))

private def usingEvent (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (a : V) (s : Events μ) : Events μ :=
  if a = 0 then emptyEvent μ else move μ u hu (λmat (T.mat a)) s

omit [IsProbabilityMeasure μ] in
private theorem usingEvent_neg (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (a : V) (s : Events μ) :
    (usingEvent μ n u T hu a s).neg = extension n u T s.neg a := by
  by_cases ha : a = 0 <;> simp [usingEvent, extension, move, ha, emptyEvent]

private theorem usingEvent_dist (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (a : V) (s t : Events μ) :
    dist (usingEvent μ n u T hu a s) (usingEvent μ n u T hu a t) ≤ dist s t := by
  by_cases ha : a = 0
  · simp only [usingEvent, ite_eq_left ha, dist_self]
    exact dist_nonneg
  · simp only [usingEvent, ite_eq_right ha]
    rw [(move_isometry μ u hu _).dist_eq]

/-- Each originally prescribed transport contributes exactly one Hamming perturbation. -/
theorem rhoUsing_lipschitz (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ) (s t : Events μ) :
    rhoUsing μ n u T t.neg ≤ rhoUsing μ n u T s.neg + 3 * dist s t := by
  let f := usingEvent μ n u T hu (first n)
  let g := usingEvent μ n u T hu (second n)
  let h := usingEvent μ n u T hu (first n + second n)
  have he (q : Events μ) : dist (xorEvent μ (f q) (g q)) (h q) = rhoUsing μ n u T q.neg := by
    change μ.real (((f q).neg ∆ (g q).neg) ∆ (h q).neg) = _
    rw [usingEvent_neg, usingEvent_neg, usingEvent_neg]
    rfl
  have hd := dist_triangle4_left (xorEvent μ (f s) (g s)) (h s)
    (xorEvent μ (f t) (g t)) (h t)
  rw [he, he] at hd
  have hfg := (xor_dist μ (f s) (g s) (f t) (g t)).trans
    (add_le_add (usingEvent_dist μ n u T hu (first n) s t)
      (usingEvent_dist μ n u T hu (second n) s t))
  have hh := usingEvent_dist μ n u T hu (first n + second n) s t
  exact hd.trans (by linarith only [hfg, hh])

/-- The full spatial lemma with the source's normalized arbitrary transports. -/
theorem correction_and_separation (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) (hErg : EventErgodic μ u) :
    (∀ A B : Set X, IsCodewordUsing μ n u T A → IsCodewordUsing μ n u T B → (¬ A =ᵐ[μ] B) →
      1 / 2 - 1 / 10000 ≤ μ.real (A ∆ B) ∧ μ.real (A ∆ B) ≤ 1 / 2 + 1 / 10000) ∧
    (∀ A : Set X, MeasurableSet A → ∃ C, IsCodewordUsing μ n u T C ∧ μ.real (A ∆ C) ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta μ n u A + rhoUsing μ n u T A)) ∧
    (∀ A : Set X, MeasurableSet A → eta μ n u A = 0 → rhoUsing μ n u T A ≤ 1 / 100 →
      ∃ C, IsCodewordUsing μ n u T C ∧ μ.real (A ∆ C) ≤ 3 * rhoUsing μ n u T A) := by
  have hCode {A} := codewordUsing_iff μ n u T hu (A := A)
  refine ⟨fun A B hA hB hn =>
    (ProbabilityBLRCorrection.correction_and_separation μ n u hu hr hErg).1
      A B (hCode.mp hA) (hCode.mp hB) hn, ?_, ?_⟩
  · intro A hA
    obtain ⟨C, hC, hd⟩ := correction_with_defect μ n u hu hr hErg hA
      (rhoUsing μ n u T A) measureReal_nonneg (fun R hR => by
        rw [← rhoUsing_eq μ n u T hu hR]
        exact rhoUsing_lipschitz μ n u T hu (⟨A, hA⟩ : Events μ)
          ⟨R, invariantSigma_le μ u _ _ hR⟩)
    exact ⟨C, hCode.mpr hC, hd⟩
  · intro A hA hη hρ
    obtain ⟨R, hR, hd⟩ := round_reference μ n u hu hA
    rw [hη, mul_zero] at hd
    have he : A =ᵐ[μ] R := measure_symmDiff_eq_zero_iff.mp
      ((measureReal_eq_zero_iff).mp (le_antisymm hd measureReal_nonneg))
    have hAe := meas_invariant_of_ae μ n u hu hA hR he
    have hrho := rhoUsing_eq μ n u T hu hAe
    rw [hrho] at hρ ⊢
    obtain ⟨C, hC, hc⟩ := sharp_correction μ n u hu hr hErg hA hη hρ
    exact ⟨C, hCode.mpr hC, hc⟩

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRManuscript
