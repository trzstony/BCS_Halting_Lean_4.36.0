module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantSigma
import Mathlib.Tactic

/-! The equivariant orbit of an arbitrary invariant sign, without any
supplied BLR check. Its predictors and failure events are literal measurable
negative events in the original p.m.p. action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRReferenceOrbit

open Filter MeasureTheory HilbertSubgroupProjection
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanAngle
open BinaryFrameTransitivity BinarySpanTransport BinaryBLRRows ProbabilityBLRAngle
open ProbabilityBLRCodeSeparation ProbabilityBLRInvariantSigma
open BinarySpanStabilizers
open scoped symmDiff

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
variable (μ : Measure X)
local notation "V" => Columns (I := I)
local notation "P" => (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A)
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)

variable (u : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)

/-- The orbit data that follows from invariance alone. Exact additivity
is intentionally absent. -/
structure OrbitFamily (u : P →* Equiv.Perm X) where
  neg : V → Set X
  measurable_neg : ∀ a, MeasurableSet (neg a)
  fixed_neg : ∀ a (g : P), g ∈ stab (line a) → actEvent u g (neg a) =ᵐ[μ] neg a
  transport : ∀ (M : (Matrix I I (ZMod 2))ˣ) a,
    actEvent u (binaryGL (A := MatrixMachineWitness.A) M) (neg a) =ᵐ[μ] neg (linearOfUnit M a)

section ReferenceOrbit

open TracialBinaryOrbit (columnMatrix columnMatrix_spec)
open BinarySpanStabilizers

local notation "M₂" => (Matrix I I (ZMod 2))ˣ
local notation "k" => binaryGL (I := I) (A := MatrixMachineWitness.A)

omit [MeasurableSpace X] in
omit [MeasurableSpace X] in
theorem actEvent_mul (r s : P) (A : Set X) :
    actEvent u (r * s) A = actEvent u r (actEvent u s A) := by
  ext x
  simp [actEvent, mul_inv_rev, Equiv.Perm.mul_def]

theorem actEvent_congr (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    (r : P) {s t : Set X} (h : s =ᵐ[μ] t) :
    actEvent u r s =ᵐ[μ] actEvent u r t :=
  (hu r⁻¹).quasiMeasurePreserving.preimage_ae_eq h

theorem orbit_of_transport (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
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

/-- The orbit of an arbitrary invariant sign is equivariant, even before
any of the BLR pair checks hold. -/
def ofReference (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    {base : V} (hb : base ≠ 0) (A : Set X) (hm : MeasurableSet A)
    (hInv : ∀ r ∈ stab (line base), actEvent u r A =ᵐ[μ] A) :
    OrbitFamily μ u where
  neg := orbit u hb A
  measurable_neg a := by
    by_cases ha : a = 0
    · simp [orbit, ha]
    · rw [orbit, dite_eq_right ha]
      exact hm.preimage (hu _).measurable
  fixed_neg a g hg := by
    by_cases ha : a = 0
    · simp [orbit, ha, actEvent]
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
    · simp [orbit, ha, map_zero, actEvent]
    · let N := columnMatrix hb a ha
      have hN : linearOfUnit N base = a := columnMatrix_spec hb a ha
      have hev := orbit_of_transport μ u hu hb A hInv N hN
      have hev' := orbit_of_transport μ u hu hb A hInv (M * N) (by rw [linearOfUnit_mul, hN])
      change actEvent u (k M) (orbit u hb A a) =ᵐ[μ] _
      refine (actEvent_congr μ u hu (k M) hev).trans (Filter.EventuallyEqSet.trans ?_ hev'.symm)
      rw [← actEvent_mul, ← map_mul]


/-- The chosen orbit at the reference coordinate is the original sign. -/
theorem ofReference_base (hu : ∀ r : P, MeasurePreserving (u r) μ μ)
    {base : V} (hb : base ≠ 0) (A : Set X) (hm : MeasurableSet A)
    (hInv : ∀ r ∈ stab (line base), actEvent u r A =ᵐ[μ] A) :
    (ofReference μ u hu hb A hm hInv).neg base =ᵐ[μ] A := by
  have h := orbit_of_transport μ u hu hb A hInv 1 (linearOfUnit_one _)
  simpa [ofReference, actEvent, Equiv.Perm.one_def] using h

end ReferenceOrbit

/-- Negative event of the predictor f_v f_(v+a). -/
def pred (f : OrbitFamily μ u) (a v : V) : Set X := f.neg v ∆ f.neg (v + a)

/-- Negative event on which the indicated BLR equation fails. -/
def fail (f : OrbitFamily μ u) (v w : V) : Set X :=
  (f.neg v ∆ f.neg w) ∆ f.neg (v + w)

theorem pred_measurable (f : OrbitFamily μ u) (a v : V) : MeasurableSet (pred μ u f a v) :=
  (f.measurable_neg v).symmDiff (f.measurable_neg (v+a))

theorem fail_measurable (f : OrbitFamily μ u) (v w : V) : MeasurableSet (fail μ u f v w) :=
  ((f.measurable_neg v).symmDiff (f.measurable_neg w)).symmDiff (f.measurable_neg (v+w))

/-- A predictor is measurable over the actual invariant sigma-algebra of
its two-vector span. -/
theorem pred_invMeasurable (f : OrbitFamily μ u) (a v : V) :
    MeasurableSet[invariantSigma μ u (stab (plane a v))] (pred μ u f a v) := by
  refine ⟨pred_measurable μ u f a v, fun g hg => ?_⟩
  rw [pred, Set.preimage_symmDiff]
  have h₁ : v ∈ plane a v := mem_plane.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h₂ : v + a ∈ plane a v := by
    apply mem_plane.mpr
    exact Or.inr (Or.inr (Or.inr (add_comm _ _)))
  exact (f.fixed_neg v g⁻¹ (spanStabilizer_anti (line_le_of_mem h₁) ((stab _).inv_mem hg))).symmDiff
    (f.fixed_neg (v + a) g⁻¹ (spanStabilizer_anti (line_le_of_mem h₂) ((stab _).inv_mem hg)))

/-- Likewise the pair failure is measurable over its two-vector span. -/
theorem fail_invMeasurable (f : OrbitFamily μ u) (v w : V) :
    MeasurableSet[invariantSigma μ u (stab (plane v w))] (fail μ u f v w) := by
  refine ⟨fail_measurable μ u f v w, fun g hg => ?_⟩
  rw [fail, Set.preimage_symmDiff, Set.preimage_symmDiff]
  have hv : v ∈ plane v w := mem_plane.mpr (Or.inr (Or.inl rfl))
  have hw : w ∈ plane v w := mem_plane.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hsum : v + w ∈ plane v w := mem_plane.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hh (a : V) (ha : a ∈ plane v w) :=
    f.fixed_neg a g⁻¹ (spanStabilizer_anti (line_le_of_mem ha) ((stab _).inv_mem hg))
  exact ((hh v hv).symmDiff (hh w hw)).symmDiff (hh _ hsum)

/-- The two row predictors can disagree only if one of the two original
independent pair relations fails. -/
theorem weak_cover (f : OrbitFamily μ u) (a v w : V) :
    pred μ u f a v ∆ pred μ u f a w ⊆ fail μ u f v w ∪ fail μ u f (v + a) (w + a) := by
  have he : v + a + (w + a) = v + w := by
    calc
      _ = (v + w) + (a + a) := by abel
      _ = _ := by rw [BinaryBLRRows.add_self, add_zero]
  intro x hx
  simp only [pred, fail, he, Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

/-- The three selected row predictors have exact even parity. -/
theorem row_parity (f : OrbitFamily μ u) (a b v : V) :
    pred μ u f a v ∆ pred μ u f b (a + v) = pred μ u f (a+b) v := by
  ext x
  simp only [pred, Set.mem_symmDiff, show a + v = v + a by abel, add_assoc]
  tauto

/-- Predictor disagreement is one of the original pair defects. -/
theorem pred_disagreement (f : OrbitFamily μ u) (a v : V) :
    pred μ u f a v ∆ f.neg a = fail μ u f v (v + a) := by
  unfold pred fail
  rw [show v + (v + a) = a by rw [← add_assoc, BinaryBLRRows.add_self, zero_add]]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRReferenceOrbit
