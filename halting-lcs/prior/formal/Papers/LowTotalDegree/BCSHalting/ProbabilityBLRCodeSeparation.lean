module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAngle
public import Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit
import Mathlib.Tactic

/-! Both sides of §7 separation on the measurable-set model of the generic
code. Functions are represented by their negative sets modulo null sets. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCodeSeparation

open Filter MeasureTheory HilbertSubgroupProjection
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanAngle
open BinaryFrameTransitivity BinarySpanTransport BinaryBLRRows ProbabilityBLRAngle
open scoped symmDiff

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
variable (μ : Measure X)
local notation "V" => Columns (I := I)
local notation "P" => (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A)
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)

variable (u : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)

/-- Measurable negative-event families with the exact invariance, equivariance,
and additivity of the orbit extension of a §7 codeword. -/
structure OrbitCode (u : P →* Equiv.Perm X) where
  neg : V → Set X
  measurable_neg : ∀ a, MeasurableSet (neg a)
  fixed_neg : ∀ a (g : P), g ∈ stab (line a) →
    (u g⁻¹) ⁻¹' neg a =ᵐ[μ] neg a
  transport : ∀ (M : (Matrix I I (ZMod 2))ˣ) a,
    (u (binaryGL (A := MatrixMachineWitness.A) M)⁻¹) ⁻¹' neg a =ᵐ[μ] neg (linearOfUnit M a)
  add_neg : ∀ a b, neg (a + b) =ᵐ[μ] neg a ∆ neg b

/-- Multiplication of signs is symmetric difference of their negative events
and preserves the full orbit code. -/
def OrbitCode.mul (a b : OrbitCode μ u) : OrbitCode μ u where
  neg v := a.neg v ∆ b.neg v
  measurable_neg v := (a.measurable_neg v).symmDiff (b.measurable_neg v)
  fixed_neg v g hg := by
    rw [Set.preimage_symmDiff]
    exact (a.fixed_neg v g hg).symmDiff (b.fixed_neg v g hg)
  transport M v := by
    rw [Set.preimage_symmDiff]
    exact (a.transport M v).symmDiff (b.transport M v)
  add_neg v w := by
    refine ((a.add_neg v w).symmDiff (b.add_neg v w)).trans (Filter.Eventually.of_forall ?_)
    intro x
    simp only [Set.mem_symmDiff]
    tauto

variable [IsProbabilityMeasure μ]

private theorem event_fixed (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    (f : OrbitCode μ u) (a : V) :
    event μ (f.measurable_neg a) ∈ fixed (koopman μ u hu) (stab (line a)) := by
  intro g hg
  change Lp.compMeasurePreserving (u g⁻¹) (hu g⁻¹)
    (event μ (f.measurable_neg a)) = _
  rw [event, Lp.indicatorConstLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2)
    (hs := (f.measurable_neg a).preimage (hu g⁻¹).measurable) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := f.measurable_neg a) (c := (1 : ℝ)),
    f.fixed_neg a g hg] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ f.neg a
  · have hp : x ∈ (u g⁻¹) ⁻¹' f.neg a := h3.mpr hx
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hx]
  · have hp : x ∉ (u g⁻¹) ⁻¹' f.neg a := fun h => hx (h3.mp h)
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hx]

omit [IsProbabilityMeasure μ] in
private theorem negative_mass_eq (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    (f : OrbitCode μ u) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    μ.real (f.neg b) = μ.real (f.neg a) := by
  obtain ⟨M, hM⟩ := nonzero_transitive ha hb
  have hTrans := f.transport M a
  rw [hM] at hTrans
  have hmass := measure_congr hTrans
  rw [(hu (binaryGL M)⁻¹).measure_preimage (f.measurable_neg a).nullMeasurableSet] at hmass
  exact congrArg ENNReal.toReal hmass.symm

omit [Fintype I] [DecidableEq I] in
private theorem lines_disjoint {a b : V} (hab : a ≠ b) : line a ⊓ line b = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rcases mem_line.mp hx.1 with he | he
  · exact he
  · rcases mem_line.mp hx.2 with hz | hz
    · exact hz
    · exact (hab (he.symm.trans hz)).elim

/-- Distinct generic codeword signs have exactly the two manuscript distance
bounds. The Hilbert ergodicity hypothesis means that invariant functions
on the original probability space are constant almost everywhere. -/
theorem codewords_separated (hu : ∀ r : P, MeasurePreserving (u r) μ μ) (f g : OrbitCode μ u)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hne : ¬ f.neg a =ᵐ[μ] g.neg a) :
    1 / 2 - 1 / 10000 ≤ μ.real (f.neg a ∆ g.neg a) ∧
      μ.real (f.neg a ∆ g.neg a) ≤ 1 / 2 + 1 / 10000 := by
  let h := OrbitCode.mul μ u f g
  change 1 / 2 - 1 / 10000 ≤ μ.real (h.neg a) ∧
    μ.real (h.neg a) ≤ 1 / 2 + 1 / 10000
  have hpos : 0 < μ.real (h.neg a) := by
    apply lt_of_le_of_ne (by positivity)
    intro hz
    have hz' : μ (h.neg a) = 0 := (measureReal_eq_zero_iff (μ := μ)).mp hz.symm
    exact hne (measure_symmDiff_eq_zero_iff.mp hz')
  have heq := negative_mass_eq μ u hu h ha hb
  have hp := congrArg ENNReal.toReal (measure_congr (h.add_neg a b))
  have hProd : μ.real (h.neg a ∆ h.neg b) = μ.real (h.neg a) :=
    hp.symm.trans (negative_mass_eq μ u hu h ha hsum)
  exact two_sided_separation_events μ u hu (line a) (line b) hr
    ((finrank_line_le _).trans (by norm_num)) ((finrank_line_le _).trans (by norm_num))
    (lines_disjoint hab) hErg (h.measurable_neg a) (h.measurable_neg b)
    (event_fixed μ u hu h a) (event_fixed μ u hu h b) hpos heq hProd


section ReferenceOrbit

open TracialBinaryOrbit (columnMatrix columnMatrix_spec)
open BinarySpanStabilizers

local notation "M₂" => (Matrix I I (ZMod 2))ˣ
local notation "k" => binaryGL (I := I) (A := MatrixMachineWitness.A)

/-- Inverse transport of negative events for a left action. -/
def actEvent (u : P →* Equiv.Perm X) (r : P) (s : Set X) : Set X := (u r⁻¹) ⁻¹' s

omit [MeasurableSpace X] in
private theorem actEvent_mul (r s : P) (A : Set X) :
    actEvent u (r * s) A = actEvent u r (actEvent u s A) := by
  ext x
  simp [actEvent, mul_inv_rev, Equiv.Perm.mul_def]

omit [IsProbabilityMeasure μ] in
private theorem actEvent_congr (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    (r : P) {s t : Set X} (h : s =ᵐ[μ] t) :
    actEvent u r s =ᵐ[μ] actEvent u r t :=
  (hu r⁻¹).quasiMeasurePreserving.preimage_ae_eq h

/-- The original negative event transported to each nonzero vector,
with the zero vector assigned the positive sign. -/
def orbit {base : V} (hb : base ≠ 0) (A : Set X) (a : V) : Set X :=
  if ha : a = 0 then ∅ else actEvent u (k (columnMatrix hb a ha)) A

omit [IsProbabilityMeasure μ] in
private theorem orbit_of_transport (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    {base a : V} (hb : base ≠ 0) (A : Set X)
    (hA : ∀ r ∈ stab (line base), actEvent u r A =ᵐ[μ] A) (M : M₂)
    (hM : linearOfUnit M base = a) : orbit u hb A a =ᵐ[μ] actEvent u (k M) A := by
  have ha : a ≠ 0 := by
    intro he
    apply hb
    apply (linearOfUnit M).injective
    rw [hM, he, map_zero]
  let N := columnMatrix hb a ha
  let R := M⁻¹ * N
  have hN : linearOfUnit N base = a := columnMatrix_spec hb a ha
  have hR : linearOfUnit R base = base := by
    rw [show R = M⁻¹ * N from rfl, linearOfUnit_mul, hN, ← hM, linearOfUnit_inv_apply]
  have hkR : k R ∈ stab (line base) := by
    apply BinaryPointwiseSpanFixer.pointwise_mem_spanStabilizer (line base)
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hR]
  rw [orbit, dite_eq_right ha]
  change actEvent u (k N) A =ᵐ[μ] _
  have hNR : N = M * R := by dsimp [R]; group
  rw [hNR, map_mul, actEvent_mul]
  exact actEvent_congr μ u hu (k M) (hA _ hkR)

/-- These are exactly the invariant reference-sign codewords of §7, here
written as negative events. No equivariance certification is supplied. -/
def ofReference (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    {base : V} (hb : base ≠ 0) (A : Set X) (hm : MeasurableSet A)
    (hInv : ∀ r ∈ stab (line base), actEvent u r A =ᵐ[μ] A)
    (hAdd : ∀ a b, orbit u hb A (a + b) =ᵐ[μ] orbit u hb A a ∆ orbit u hb A b) :
    OrbitCode μ u where
  neg := orbit u hb A
  measurable_neg a := by
    by_cases ha : a = 0
    · simp [orbit, ha]
    · rw [orbit, dite_eq_right ha]
      exact hm.preimage (hu _).measurable
  fixed_neg a g hg := by
    by_cases ha : a = 0
    · simp [orbit, ha]
    · let M := columnMatrix hb a ha
      have hM : linearOfUnit M base = a := columnMatrix_spec hb a ha
      have hev := orbit_of_transport μ u hu hb A hInv M hM
      change actEvent u g (orbit u hb A a) =ᵐ[μ] _
      refine (actEvent_congr μ u hu g hev).trans (Filter.EventuallyEqSet.trans ?_ hev.symm)
      rw [← hM, line, BinarySpanCovariance.line_stabilizer_covariance] at hg
      obtain ⟨s, hs, hgs⟩ := hg
      change k M * s * (k M)⁻¹ = g at hgs
      have hcomm : g * k M = k M * s := by rw [← hgs]; group
      rw [← actEvent_mul, hcomm, actEvent_mul]
      exact actEvent_congr μ u hu (k M) (hInv s hs)
  transport M a := by
    by_cases ha : a = 0
    · simp [orbit, ha, map_zero]
    · let N := columnMatrix hb a ha
      have hN : linearOfUnit N base = a := columnMatrix_spec hb a ha
      have hev := orbit_of_transport μ u hu hb A hInv N hN
      have hev' := orbit_of_transport μ u hu hb A hInv (M * N) (by rw [linearOfUnit_mul, hN])
      change actEvent u (k M) (orbit u hb A a) =ᵐ[μ] _
      refine (actEvent_congr μ u hu (k M) hev).trans (Filter.EventuallyEqSet.trans ?_ hev'.symm)
      rw [← actEvent_mul, ← map_mul]
  add_neg := hAdd

omit [IsProbabilityMeasure μ] in
/-- The orbit retains the original reference sign, modulo its original null sets. -/
theorem ofReference_base (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    {base : V} (hb : base ≠ 0) (A : Set X) (hm : MeasurableSet A)
    (hInv : ∀ r ∈ stab (line base), actEvent u r A =ᵐ[μ] A)
    (hAdd : ∀ a b, orbit u hb A (a + b) =ᵐ[μ] orbit u hb A a ∆ orbit u hb A b) :
    (ofReference μ u hu hb A hm hInv hAdd).neg base =ᵐ[μ] A := by
  have h := orbit_of_transport μ u hu hb A hInv 1 (linearOfUnit_one _)
  simpa [ofReference, actEvent, Equiv.Perm.one_def] using h


/-- Both bounds on the original two reference signs, with code membership
stated as in §7: invariance of the original sign and additivity of its
chosen transported extension. -/
theorem reference_codewords_separated (hu : ∀ r : P, MeasurePreserving (u r) μ μ) {a b : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hInvA : ∀ r ∈ stab (line a), actEvent u r A =ᵐ[μ] A)
    (hInvB : ∀ r ∈ stab (line a), actEvent u r B =ᵐ[μ] B)
    (hAddA : ∀ v w, orbit u ha A (v + w) =ᵐ[μ] orbit u ha A v ∆ orbit u ha A w)
    (hAddB : ∀ v w, orbit u ha B (v + w) =ᵐ[μ] orbit u ha B v ∆ orbit u ha B w)
    (hne : ¬ A =ᵐ[μ] B) :
    1 / 2 - 1 / 10000 ≤ μ.real (A ∆ B) ∧ μ.real (A ∆ B) ≤ 1 / 2 + 1 / 10000 := by
  let f := ofReference μ u hu ha A hA hInvA hAddA
  let g := ofReference μ u hu ha B hB hInvB hAddB
  have hf : f.neg a =ᵐ[μ] A := ofReference_base μ u hu ha A hA hInvA hAddA
  have hg : g.neg a =ᵐ[μ] B := ofReference_base μ u hu ha B hB hInvB hAddB
  have hd : μ.real (f.neg a ∆ g.neg a) = μ.real (A ∆ B) :=
    congrArg ENNReal.toReal (measure_congr (hf.symmDiff hg))
  rw [← hd]
  exact codewords_separated μ u hu f g hr hErg ha hb hab hsum
    (fun he => hne (hf.symm.trans (he.trans hg)))

end ReferenceOrbit

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCodeSeparation
