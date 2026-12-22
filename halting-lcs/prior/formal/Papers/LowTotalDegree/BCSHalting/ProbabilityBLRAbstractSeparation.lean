module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCorrection
import Mathlib.Tactic

/-! The two-sided abstract separation result, reduced to the single
sign-orbit law of the symmetric difference of two codewords. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractSeparation

open MeasureTheory Filter Set
open ProbabilityBLRAbstractOrbitLaw ProbabilityBLRAbstractOrbitCovariance
open ProbabilityBLRAbstractPullback ProbabilityBLRAbstractCorrection
open ProbabilityBLRManuscript ProbabilityBLRInvariantIteration ProbabilityBLRSignCompleteness
open ProbabilityBLRCodeSeparation ProbabilityBLRInvariantSigma
open TracialBLRCorrectionSeparation (first)
open TracialPOneSignRounding EJPOneProjection EJPrecisionBounds
open BinaryCoordinateStabilizer BinaryBLRRows BinarySpanAngle
open CorrectedCodeMatrixAction BinarySpanTransport BinaryLinearElementary
open scoped ENNReal symmDiff

variable {B X : Type} [MeasurableSpace X] [MetricSpace B]
variable (n : ℕ) (T : Transports n)
local notation "V" => Fin (n + 4) → ZMod 2
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "λmat" => binaryGL (A := MatrixMachineWitness.A)

variable (M : AbstractSigns n B)
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (u : CoordGroup n →* Equiv.Perm X)
variable (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
variable (F : Pullback n M μ u hu)

private theorem eq_of_image {A D : Events μ} (h : F.image A = F.image D) :
    A.neg =ᵐ[μ] D.neg := by
  apply (dist_zero_iff μ A D).mp
  rw [← F.isometry.dist_eq, h, dist_self]

private def extEvent (A : Events μ) (a : V) : Events μ :=
  if a = 0 then emptyEvent μ else move μ u hu (λmat (T.mat a)) A

omit [IsProbabilityMeasure μ] in
private theorem extEvent_neg (A : Events μ) (a : V) :
    (extEvent n T μ u hu A a).neg = extension n u T A.neg a := by
  by_cases ha : a = 0 <;> simp [extEvent, extension, emptyEvent, move, ha]

private theorem map_extEvent (A : Events μ) (a : V) :
    F.image (extEvent n T μ u hu A a) = extensionIn n M T (F.image A) a := by
  by_cases ha : a = 0
  · simp only [extEvent, extensionIn, ite_eq_left ha, F.map_zero]
  · simp only [extEvent, extensionIn, ite_eq_right ha, F.equivariant]

/-- Pullback reflects the exact reference subgroup and all binary equations. -/
theorem codeword_of_image (A : Events μ) (hA : codewordIn n M T (F.image A)) :
    IsCodewordUsing μ n u T A.neg := by
  refine ⟨⟨A.measurable_neg, fun g hg => ?_⟩, fun a b => ?_⟩
  · have he : F.image (move μ u hu g⁻¹ A) = F.image A :=
      (F.equivariant g⁻¹ A).trans (hA.1 g⁻¹ ((stab _).inv_mem hg))
    simpa only [move, actEvent, inv_inv] using eq_of_image n M μ u hu F he
  · have he := (map_extEvent n T M μ u hu F A (a+b)).trans
      ((hA.2 a b).trans (((congrArg₂ M.xor (map_extEvent n T M μ u hu F A a)
        (map_extEvent n T M μ u hu F A b)).symm).trans (F.map_xor _ _).symm))
    have h := eq_of_image n M μ u hu F he
    change (extEvent n T μ u hu A (a+b)).neg =ᵐ[μ]
      (extEvent n T μ u hu A a).neg ∆ (extEvent n T μ u hu A b).neg at h
    simpa only [extEvent_neg] using h

omit [IsProbabilityMeasure μ] in
private theorem spatial_zero_code : IsCodewordUsing μ n u T ∅ := by
  refine ⟨@MeasurableSet.empty X (invariantSigma μ u (stab (line (first n)))), fun a b => ?_⟩
  have he (x : V) : extension n u T ∅ x = ∅ := by
    by_cases hx : x = 0 <;> simp [extension, hx, actEvent]
  rw [he, he, he, symmDiff_self]
  rfl

variable [BooleanAlgebra B] [CompleteSpace B]
variable (m : Mass B) (v : CoordGroup n →* Equiv.Perm B)
variable (hOrder : ∀ g, Monotone (v g))
variable (hDist : ∀ a b : B, dist a b = (m.value (a ∆ b)).toReal)
variable (hMass : ∀ g a, m.value (v g a) = m.value a)
variable (hErg : ∀ a : B, (∀ g, v g a = a) → a = ⊥ ∨ a = ⊤)

include hOrder hDist hMass in
theorem nonzero_codeword_near_half (hr : 10 ^ (12 : ℕ) ≤ n + 4) (A : B)
    (hA : codewordIn n (abstractSigns n v hErg) T A) (hne : A ≠ ⊥) :
    1 / 2 - 1 / 10000 ≤ dist A ⊥ ∧ dist A ⊥ ≤ 1 / 2 + 1 / 10000 := by
  let μ₀ := law m (orbitFamily n v A)
  let M₀ := abstractSigns n v hErg
  let hShift := orbit_shift_preserves m n v hOrder hMass A
  let P := orbitPullback m n v (hOrder := hOrder) (hDist := hDist)
    (hMass := hMass) (hErg := hErg) (A := A)
  let a := rootEvent m n v A
  have ha : P.image a = A := pullback_root (m := m) (n := n) (v := v) (hOrder := hOrder)
    (hDist := hDist) (hMass := hMass) (hErg := hErg) (A := A)
  have hz : P.image (emptyEvent μ₀) = ⊥ := P.map_zero
  have he : dist a (emptyEvent μ₀) = dist A ⊥ := by
    rw [← P.isometry.dist_eq, ha, hz]
  have hCode : IsCodewordUsing μ₀ n shift T a.neg := by
    apply codeword_of_image n T M₀ μ₀ shift hShift P a
    rw [ha]
    exact hA
  have hNe : ¬ a.neg =ᵐ[μ₀] ∅ := fun h => by
    have he0 : dist A ⊥ = 0 := he.symm.trans ((dist_zero_iff μ₀ a (emptyEvent μ₀)).mpr h)
    exact hne (dist_eq_zero.mp he0)
  have h := (ProbabilityBLRManuscript.correction_and_separation μ₀ n shift T hShift hr
    (spatial_ergodic n M₀ μ₀ shift hShift P)).1 a.neg ∅ hCode
    (spatial_zero_code n T μ₀ shift) hNe
  change 1 / 2 - 1 / 10000 ≤ dist a (emptyEvent μ₀) ∧
    dist a (emptyEvent μ₀) ≤ 1 / 2 + 1 / 10000 at h
  exact he ▸ h

include hOrder in
omit [MetricSpace B] [CompleteSpace B] in
private theorem action_xor (g : CoordGroup n) (A B₀ : B) :
    v g (A ∆ B₀) = v g A ∆ v g B₀ := by
  let e : B ≃o B := (v g).toOrderIso (hOrder g) (by
    change Monotone (((v g)⁻¹ : Equiv.Perm B) : B → B)
    rw [← map_inv]
    exact hOrder g⁻¹)
  change e (A ∆ B₀) = e A ∆ e B₀
  calc
    e (A ∆ B₀) = e (A \ B₀) ⊔ e (B₀ \ A) := map_sup e _ _
    _ = e A ∆ e B₀ := congrArg₂ (· ⊔ ·) (map_sdiff' e A B₀) (map_sdiff' e B₀ A)

include hOrder in
omit [MetricSpace B] [CompleteSpace B] in
private theorem codeword_xor {A B₀ : B}
    (hA : codewordIn n (abstractSigns n v hErg) T A)
    (hB : codewordIn n (abstractSigns n v hErg) T B₀) :
    codewordIn n (abstractSigns n v hErg) T (A ∆ B₀) := by
  let M₀ := abstractSigns n v hErg
  have hExt (a : V) :
      extensionIn n M₀ T (A ∆ B₀) a = extensionIn n M₀ T A a ∆ extensionIn n M₀ T B₀ a := by
    by_cases ha : a = 0
    · simp [extensionIn, ha, M₀, abstractSigns]
    · simp only [extensionIn, ite_eq_right ha, M₀, abstractSigns]
      exact action_xor n v hOrder _ _ _
  refine ⟨fun g hg => ?_, fun a b => ?_⟩
  · change v g (A ∆ B₀) = A ∆ B₀
    rw [action_xor n v hOrder g A B₀]
    exact congrArg₂ (· ∆ ·) (hA.1 g hg) (hB.1 g hg)
  · change extensionIn n M₀ T (A ∆ B₀) (a+b) =
      extensionIn n M₀ T (A ∆ B₀) a ∆ extensionIn n M₀ T (A ∆ B₀) b
    rw [hExt, hExt, hExt, hA.2, hB.2]
    exact (symmDiff_symmDiff_symmDiff_comm
      (a := extensionIn n M₀ T A a) (b := extensionIn n M₀ T A b)
      (c := extensionIn n M₀ T B₀ a) (d := extensionIn n M₀ T B₀ b))

include hOrder hDist hMass in
/-- The exact two-sided separation bound on every complete Hamming-metric
Boolean probability algebra with the original prescribed transports. -/
theorem codewords_separated (hr : 10 ^ (12 : ℕ) ≤ n + 4) (A B₀ : B)
    (hA : codewordIn n (abstractSigns n v hErg) T A)
    (hB : codewordIn n (abstractSigns n v hErg) T B₀) (hne : A ≠ B₀) :
    1 / 2 - 1 / 10000 ≤ dist A B₀ ∧ dist A B₀ ≤ 1 / 2 + 1 / 10000 := by
  have h := nonzero_codeword_near_half n T m v hOrder hDist hMass hErg hr (A ∆ B₀)
    (codeword_xor n T v hOrder hErg hA hB) (fun he => hne (symmDiff_eq_bot.mp he))
  have he : dist (A ∆ B₀) (⊥ : B) = dist A B₀ := by rw [hDist, hDist, symmDiff_bot]
  exact he ▸ h

include hOrder hDist hMass in
/-- All three statements of §7 in the abstract, complete Hamming-metric
probability algebra, with the same prescribed transports. -/
theorem correction_and_separation (hr : 10 ^ (12 : ℕ) ≤ n + 4) :
    let M := abstractSigns n v hErg
    (∀ A D, codewordIn n M T A → codewordIn n M T D → A ≠ D →
      1 / 2 - 1 / 10000 ≤ dist A D ∧ dist A D ≤ 1 / 2 + 1 / 10000) ∧
    (∀ A, ∃ C, codewordIn n M T C ∧ dist A C ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (etaIn n M A + rhoIn n M T A)) ∧
    (∀ A, etaIn n M A = 0 → rhoIn n M T A ≤ 1 / 100 →
      ∃ C, codewordIn n M T C ∧ dist A C ≤ 3 * rhoIn n M T A) := by
  have h (A : B) := ProbabilityBLRAbstractCorrection.correction
    (m := m) (n := n) (v := v) (hOrder := hOrder) (hDist := hDist)
    (hMass := hMass) (hErg := hErg) (A := A) T hr
  exact ⟨codewords_separated n T m v hOrder hDist hMass hErg hr,
    fun A => (h A).1, fun A => (h A).2⟩

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractSeparation
