module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRSignCompleteness
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantStep
public import Papers.LowTotalDegree.BCSHalting.SignCorrectionIteration
import Mathlib.Tactic

/-! Metrics and the geometric correction limit on the original spatial
action. The resulting zero pair defect is promoted to the full orbit code. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantIteration

open MeasureTheory Filter Set ProbabilityBLRInvariantSigma
open ProbabilityBLRSignCompleteness ProbabilityBLRCodeSeparation ProbabilityBLRReferenceOrbit
open ProbabilityBLRMeanCovariance ProbabilityBLRInvariantStep
open ProbabilityBLRAngle HilbertSubgroupProjection
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanAngle
open BinaryFrameTransitivity BinaryBLRRows
open scoped symmDiff

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
local notation "V" => Columns (I := I)
local notation "P" => elementary I MatrixMachineWitness.A
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)

variable (u : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)
variable (hu : ∀ g : P, MeasurePreserving (u g) μ μ)

/-- The measured-set metric identifies exactly the original a.e. signs. -/
theorem dist_zero_iff (a b : Events μ) : dist a b = 0 ↔ a.neg =ᵐ[μ] b.neg :=
  (measureReal_eq_zero_iff (μ := μ)).trans measure_symmDiff_eq_zero_iff

/-- Transport the original negative event by inverse pullback. -/
def move (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (g : P) (a : Events μ) : Events μ :=
  ⟨actEvent u g a.neg, a.measurable_neg.preimage (hu g⁻¹).measurable⟩

theorem move_isometry (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (g : P) : Isometry (move μ u hu g) := by
  apply Isometry.of_dist_eq
  intro a b
  change μ.real (((u g⁻¹) ⁻¹' a.neg) ∆ ((u g⁻¹) ⁻¹' b.neg)) = μ.real (a.neg ∆ b.neg)
  rw [← Set.preimage_symmDiff, (hu g⁻¹).measureReal_preimage
    (a.measurable_neg.symmDiff b.measurable_neg).nullMeasurableSet]

/-- The closed subset of measured events invariant under a fixed subgroup. -/
def invariantSet (H : Subgroup P) : Set (Events μ) :=
  {a | MeasurableSet[invariantSigma μ u H] a.neg}

theorem invariantSet_closed (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (H : Subgroup P) : IsClosed (invariantSet μ u H) := by
  have he : invariantSet μ u H =
      ⋂ g : H, {a | dist (move μ u hu (g.val)⁻¹ a) a = 0} := by
    ext a
    simp only [invariantSet, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro ha g
      exact (dist_zero_iff μ _ _).mpr (by simpa [move, actEvent] using ha.2 g g.property)
    · intro ha
      refine ⟨a.measurable_neg, fun g hg => ?_⟩
      simpa [move, actEvent] using (dist_zero_iff μ _ _).mp (ha ⟨g, hg⟩)
  rw [he]
  exact isClosed_iInter fun g => isClosed_eq
    ((move_isometry μ u hu (g.val)⁻¹).continuous.dist continuous_id) continuous_const

/-- A Cauchy sequence of invariant signs has an invariant limit. -/
theorem complete_fixed (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (H : Subgroup P) : CompleteSpace (invariantSet μ u H) :=
  let _ : CompleteSpace (Events μ) := complete_events μ
  (invariantSet_closed μ u hu H).isComplete.completeSpace_coe

/-- Multiplication of signs is symmetric difference. -/
def xorEvent (a b : Events μ) : Events μ :=
  ⟨a.neg ∆ b.neg, a.measurable_neg.symmDiff b.measurable_neg⟩

theorem xor_dist (a b a' b' : Events μ) :
    dist (xorEvent μ a b) (xorEvent μ a' b') ≤ dist a a' + dist b b' := by
  change μ.real ((a.neg ∆ b.neg) ∆ (a'.neg ∆ b'.neg)) ≤ _
  have he : (a.neg ∆ b.neg) ∆ (a'.neg ∆ b'.neg) =
      (a.neg ∆ a'.neg) ∆ (b.neg ∆ b'.neg) := by
    ext x
    simp only [Set.mem_symmDiff]
    tauto
  rw [he]
  exact (measureReal_mono (by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto)).trans (measureReal_union_le _ _)

theorem xor_continuous : Continuous (fun p : Events μ × Events μ => xorEvent μ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / 2, by positivity, fun q hq => ?_⟩
  have hq' := max_lt_iff.mp hq
  exact (xor_dist μ q.1 q.2 p.1 p.2).trans_lt (by linarith only [hq'.1, hq'.2])

/-- The positive sign as a measured event. -/
def emptyEvent : Events μ := ⟨∅, MeasurableSet.empty⟩

/-- One coordinate of the chosen orbit, including the zero case. -/
def orbitEvent (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (a : V) (s : Events μ) : Events μ :=
  if ha : a = 0 then emptyEvent μ
  else move μ u hu
    (binaryGL (A := MatrixMachineWitness.A) (TracialBinaryOrbit.columnMatrix hb a ha)) s

omit [IsProbabilityMeasure μ] in
theorem orbitEvent_neg (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (a : V) (s : Events μ) :
    (orbitEvent μ u hu hb a s).neg = orbit u hb s.neg a := by
  by_cases ha : a = 0 <;> simp [orbitEvent, orbit, ha, move, emptyEvent]

theorem orbitEvent_dist (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (a : V) (s t : Events μ) :
    dist (orbitEvent μ u hu hb a s) (orbitEvent μ u hu hb a t) ≤ dist s t := by
  by_cases ha : a = 0
  · simp only [orbitEvent, dite_eq_left ha, dist_self]
    exact dist_nonneg
  · simp only [orbitEvent, dite_eq_right ha]
    rw [(move_isometry μ u hu _).dist_eq]

theorem orbitEvent_continuous (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (a : V) :
    Continuous (orbitEvent μ u hu hb a) := by
  change Continuous (fun s : Events μ => orbitEvent μ u hu hb a s)
  by_cases ha : a = 0
  · simpa only [orbitEvent, dite_eq_left ha] using
      (continuous_const : Continuous (fun _ : Events μ => emptyEvent μ))
  · simp only [orbitEvent, dite_eq_right ha]
    exact (move_isometry μ u hu _).continuous

/-- The literal manuscript pair defect is continuous in Hamming distance. -/
theorem defect_continuous (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (b : V) :
    Continuous (fun s : Events μ => defect μ u hb s.neg b) := by
  let f := orbitEvent μ u hu hb base
  let g := orbitEvent μ u hu hb b
  let h := orbitEvent μ u hu hb (base+b)
  have he (s : Events μ) : dist (xorEvent μ (f s) (g s)) (h s) = defect μ u hb s.neg b := by
    change μ.real (((f s).neg ∆ (g s).neg) ∆ (h s).neg) = _
    rw [orbitEvent_neg, orbitEvent_neg, orbitEvent_neg]
    rfl
  simp_rw [← he]
  exact ((xor_continuous μ).comp ((orbitEvent_continuous μ u hu hb base).prodMk
    (orbitEvent_continuous μ u hu hb b))).dist (orbitEvent_continuous μ u hu hb (base+b))

/-- The exact perturbation cost of three transported sign slots. -/
theorem defect_lipschitz (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base : V} (hb : base ≠ 0) (b : V) (s t : Events μ) :
    defect μ u hb t.neg b ≤ defect μ u hb s.neg b + 3 * dist s t := by
  let f := orbitEvent μ u hu hb base
  let g := orbitEvent μ u hu hb b
  let h := orbitEvent μ u hu hb (base+b)
  have he (q : Events μ) : dist (xorEvent μ (f q) (g q)) (h q) = defect μ u hb q.neg b := by
    change μ.real (((f q).neg ∆ (g q).neg) ∆ (h q).neg) = _
    rw [orbitEvent_neg, orbitEvent_neg, orbitEvent_neg]
    rfl
  have hd := dist_triangle4_left (xorEvent μ (f s) (g s)) (h s)
    (xorEvent μ (f t) (g t)) (h t)
  rw [he, he] at hd
  have hfg := (xor_dist μ (f s) (g s) (f t) (g t)).trans
    (add_le_add (orbitEvent_dist μ u hu hb base s t) (orbitEvent_dist μ u hu hb b s t))
  have hh := orbitEvent_dist μ u hu hb (base+b) s t
  exact hd.trans (by linarith only [hfg, hh])

/-- Zero defect for one independent pair forces all exact code equations. -/
theorem exact_code_of_zero (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    {base b : V} (hb : base ≠ 0)
    (hPair : LinearIndependent (ZMod 2) ![base, b]) {A : Set X}
    (hA : MeasurableSet[invariantSigma μ u (stab (line base))] A)
    (hZero : defect μ u hb A b = 0) :
    ∀ v w, orbit u hb A (v + w) =ᵐ[μ] orbit u hb A v ∆ orbit u hb A w := by
  let f := ProbabilityBLRReferenceOrbit.ofReference μ u hu hb A (invariantSigma_le μ u _ _ hA)
    (fun g hg => hA.2 _ ((stab _).inv_mem hg))
  intro v w
  by_cases hv : v = 0
  · subst v
    simp [orbit, ← Set.bot_eq_empty]
  by_cases hw : w = 0
  · subst w
    simp [orbit, ← Set.bot_eq_empty]
  by_cases he : v = w
  · subst w
    simp [orbit, BinaryBLRRows.add_self]
  have hVW := independent_pair_of_distinct hv hw he
  have h := defect_uniform μ u hu f hVW hPair
  change μ.real ((orbit u hb A v ∆ orbit u hb A w) ∆ orbit u hb A (v+w)) =
    defect μ u hb A b at h
  rw [hZero] at h
  exact (measure_symmDiff_eq_zero_iff.mp ((measureReal_eq_zero_iff (μ := μ)).mp h)).symm

/-- Exact generic correction of an invariant spatial sign at small defect,
with the original sharp constant three. -/
theorem invariant_correction (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    {base b : V} (hb : base ≠ 0) (hb' : b ≠ 0) (hSum : base + b ≠ 0)
    (hPair : LinearIndependent (ZMod 2) ![base, b])
    {A : Set X} (hA : MeasurableSet[invariantSigma μ u (stab (line base))] A)
    (hSmall : defect μ u hb A b ≤ 1 / 100) :
    ∃ R, MeasurableSet[invariantSigma μ u (stab (line base))] R ∧
      (∀ x y, orbit u hb R (x+y) =ᵐ[μ] orbit u hb R x ∆ orbit u hb R y) ∧
      μ.real (A ∆ R) ≤ 3 * defect μ u hb A b := by
  let F := invariantSet μ u (stab (line base))
  let _ : CompleteSpace F := complete_fixed μ u hu _
  let ρ : F → ℝ := fun s => defect μ u hb s.val.neg b
  let a : F := ⟨⟨A, invariantSigma_le μ u _ _ hA⟩, hA⟩
  have hρ : Continuous ρ := (defect_continuous μ u hu hb b).comp continuous_subtype_val
  have hOne (s : F) (hs : ρ s ≤ 1 / 100) :
      ∃ t : F, dist s t ≤ 2 * ρ s ∧ ρ t ≤ SignCorrectionIteration.rate * ρ s := by
    obtain ⟨R, hR, hd, hSte⟩ := invariant_step μ u hu hr hErg hb hb' hSum hPair s.property hs
    exact ⟨⟨⟨R, invariantSigma_le μ u _ _ hR⟩, hR⟩, hd, hSte⟩
  obtain ⟨c, hz, hd⟩ := SignCorrectionIteration.exact_of_one_step ρ hρ
    (fun _ => measureReal_nonneg (μ := μ)) hOne a hSmall
  exact ⟨c.val.neg, c.property, exact_code_of_zero μ u hu hb hPair c.property hz, hd⟩

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantIteration
