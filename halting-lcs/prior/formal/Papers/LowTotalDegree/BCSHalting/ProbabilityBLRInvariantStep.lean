module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRowBounds
import Mathlib.Tactic

/-! The actual simultaneous three-row contraction for an invariant sign
on an arbitrary spatial probability-preserving action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantStep

open MeasureTheory Filter Set
open ProbabilityBLRAngle ProbabilityBLRCodeSeparation ProbabilityBLRInvariantSigma
open ProbabilityBLRConditionalEvents ProbabilityBLRMaskedSigns ProbabilityBLRReferenceOrbit
open ProbabilityBLRMeanCovariance ProbabilityBLRParityRows ProbabilityBLRRowBounds
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanAngle
open BinaryBLRRows BinarySpanTransport BinarySpanCovariance BinarySpanStabilizers
open HilbertSubgroupProjection
open scoped symmDiff

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
local notation "V" => Columns (I := I)
local notation "P" => elementary I MatrixMachineWitness.A
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "k" => binaryGL (I := I) (A := MatrixMachineWitness.A)

variable (u : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)
variable (hu : ∀ g : P, MeasurePreserving (u g) μ μ)

/-- Majority with the specified positive tie convention is the negative
event of the actual signed mean. -/
theorem majority_as_negative (H : Subgroup P) {D : Set X} (hD : MeasurableSet D) :
    majority μ u H D =ᵐ[μ] {x | mean μ u H (signValue D) x < 0} := by
  refine ((mean_sign μ u H hD).mono fun x hx => ?_).set_eq
  change (1 / 2 < condProb μ u H D x) ↔ mean μ u H (signValue D) x < 0
  rw [hx]
  constructor <;> intro h <;> linarith only [h]

omit [IsProbabilityMeasure μ] in
/-- The actual output majority is an invariant reference sign. -/
theorem majority_invariant (H : Subgroup P) (D : Set X) (g : P) (hg : g ∈ H) :
    actEvent u g (majority μ u H D) =ᵐ[μ] majority μ u H D :=
  (majority_measurable μ u H D).2 _ (H.inv_mem hg)

/-- The corrected sign at every nonzero column is precisely the transported
majority at the reference column. Auxiliary predictor choices are immaterial. -/
theorem majority_orbit (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (f : OrbitFamily μ u) {base a v₀ v : V}
    (hb : base ≠ 0) (ha : a ≠ 0) (hv₀ : v₀ ∉ line base) (hv : v ∉ line a) :
    majority μ u (stab (line a)) (pred μ u f a v) =ᵐ[μ]
      orbit u hb (majority μ u (stab (line base)) (pred μ u f base v₀)) a := by
  let M := TracialBinaryOrbit.columnMatrix hb a ha
  have hM : linearOfUnit M base = a := TracialBinaryOrbit.columnMatrix_spec hb a ha
  have hv' : linearOfUnit M v₀ ∉ line a := by
    intro hv1
    rcases mem_line.mp hv1 with he | he
    · apply hv₀
      exact mem_line.mpr (Or.inl ((linearOfUnit M).injective (by rw [he, map_zero])))
    · exact hv₀ (mem_line.mpr (Or.inr ((linearOfUnit M).injective (he.trans hM.symm))))
  let B := pred μ u f base v₀
  let D := pred μ u f a v
  let R := majority μ u (stab (line base)) B
  have hB := pred_measurable μ u f base v₀
  have hD := pred_measurable μ u f a v
  have hM' : stab (line a) = (stab (line base)).map (MulAut.conj (k M)).toMonoidHom := by
    rw [← hM, line, line_stabilizer_covariance]
    rfl
  have hm := mean_transport μ u hu (k M) (stab (line base)) hB
  rw [← hM'] at hm
  have he := pred_transport μ u f M base v₀
  rw [hM] at he
  have hMean := common_line_mean μ u hu f
    (independent_of_notMem_line ha hv) (independent_of_notMem_line ha hv')
  have hAE : mean μ u (stab (line a)) (signValue D) =ᵐ[μ]
      mean μ u (stab (line base)) (signValue B) ∘ u (k M)⁻¹ :=
    hMean.trans ((mean_congr μ u (stab (line a)) he).symm.trans hm)
  have hAct : {x | mean μ u (stab (line a)) (signValue D) x < 0} =ᵐ[μ]
      (u (k M)⁻¹) ⁻¹' {x | mean μ u (stab (line base)) (signValue B) x < 0} := by
    exact (hAE.mono fun x hx => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hx]
      rfl).set_eq
  have hR : ∀ g ∈ stab (line base), actEvent u g R =ᵐ[μ] R :=
    majority_invariant μ u _ _
  exact (majority_as_negative μ u (stab (line a)) hD).trans
    (hAct.trans ((actEvent_congr μ u hu (k M)
      (majority_as_negative μ u (stab (line base)) hB).symm).trans
        (orbit_of_transport μ u hu hb R hR M hM).symm))

/-- Exact defect of the original sign, computed on the original binary pair
and its prescribed binary transports. -/
def defect {base : V} (hb : base ≠ 0) (A : Set X) (b : V) : ℝ :=
  μ.real ((orbit u hb A base ∆ orbit u hb A b) ∆ orbit u hb A (base+b))

set_option maxHeartbeats 3000000 in
-- Elaborate the full decreasing step including the three plane rows.
/-- The manuscript's invariant one-step correction for an arbitrary spatial
p.m.p. action, with the exact 2ρ move and 3600·10⁻⁸ρ residual. -/
theorem invariant_step (hu : ∀ g : P, MeasurePreserving (u g) μ μ)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    {base b : V} (hb : base ≠ 0) (hb' : b ≠ 0) (hSum : base + b ≠ 0)
    (hPair : LinearIndependent (ZMod 2) ![base, b])
    {A : Set X} (hA : MeasurableSet[invariantSigma μ u (stab (line base))] A)
    (hSmall : defect μ u hb A b ≤ 1 / 100) :
    ∃ R, MeasurableSet[invariantSigma μ u (stab (line base))] R ∧
      μ.real (A ∆ R) ≤ 2 * defect μ u hb A b ∧
      defect μ u hb R b ≤ 3600 * (1 / 10000 : ℝ) ^ 2 * defect μ u hb A b := by
  let W := plane base b
  have hI : 3 ≤ Fintype.card I := (by norm_num : 3 ≤ 10 ^ (12 : ℕ)).trans hr
  obtain ⟨v, hv⟩ := exists_outside_plane hI base b
  have hBase : base ∈ W := mem_plane.mpr (Or.inr (Or.inl rfl))
  have hB : b ∈ W := mem_plane.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hABW : base + b ∈ W := W.add_mem hBase hB
  have hv' : base + v ∉ W := by
    intro hh
    have he := W.add_mem hBase hh
    rw [← add_assoc, BinaryBLRRows.add_self, zero_add] at he
    exact hv he
  have hL₁ : v ∉ line base := fun he => hv (line_le_of_mem hBase he)
  have hL₂ : base + v ∉ line b := fun he => hv' (line_le_of_mem hB he)
  have hL₃ : v ∉ line (base + b) := fun he => hv (line_le_of_mem hABW he)
  have hA' := invariantSigma_le μ u _ _ hA
  have hInv (g : P) (hg : g ∈ stab (line base)) : actEvent u g A =ᵐ[μ] A :=
    hA.2 _ ((stab _).inv_mem hg)
  let f := ProbabilityBLRReferenceOrbit.ofReference μ u hu hb A hA' hInv
  let D₁ := pred μ u f base v
  let D₂ := pred μ u f b (base+v)
  let D₃ := pred μ u f (base+b) v
  let R := majority μ u (stab (line base)) D₁
  let R₂ := majority μ u (stab (line b)) D₂
  let R₃ := majority μ u (stab (line (base+b))) D₃
  have hR := majority_measurable μ u (stab (line base)) D₁
  have hRInv : ∀ g ∈ stab (line base), actEvent u g R =ᵐ[μ] R := majority_invariant μ u _ _
  have hR' : R =ᵐ[μ] orbit u hb R base := by
    simpa [actEvent, Equiv.Perm.one_def] using
      (orbit_of_transport μ u hu hb R hRInv 1 (linearOfUnit_one _)).symm
  have hR₂ : R₂ =ᵐ[μ] orbit u hb R b :=
    majority_orbit μ u hu f hb hb' hL₁ hL₂
  have hR₃ : R₃ =ᵐ[μ] orbit u hb R (base+b) :=
    majority_orbit μ u hu f hb hSum hL₁ hL₃
  have hρR : defect μ u hb R b = μ.real ((R ∆ R₂) ∆ R₃) := by
    unfold defect
    exact (congrArg ENNReal.toReal (measure_congr ((hR'.symmDiff hR₂).symmDiff hR₃))).symm
  have hρA : defect μ u hb A b = μ.real (fail μ u f base b) := rfl
  have hNear := majority_near μ u (stab (line base)) hA (pred_measurable μ u f base v)
  have hABase := ProbabilityBLRReferenceOrbit.ofReference_base μ u hu hb A hA' hInv
  have hD₁ : μ.real (A ∆ D₁) = defect μ u hb A b := by
    have he := congrArg ENNReal.toReal (measure_congr (hABase.symm.symmDiff
      (rfl : D₁ = D₁).eventuallyEqSet))
    change μ.real (A ∆ D₁) = μ.real (f.neg base ∆ D₁) at he
    rw [symmDiff_comm (f.neg base) D₁, pred_disagreement μ u f base v] at he
    exact he.trans ((defect_uniform μ u hu f (alternate_pred_pair hb hL₁) hPair).trans hρA.symm)
  change μ.real (A ∆ R) ≤ 2 * μ.real (A ∆ D₁) at hNear
  rw [hD₁] at hNear
  have hError := parity_failure_le_exceptions μ u (stab W) (stab (line base))
    (stab (line b)) (stab (line (base+b))) (spanStabilizer_anti (line_le_of_mem hBase))
    (spanStabilizer_anti (line_le_of_mem hB)) (spanStabilizer_anti (line_le_of_mem hABW))
    (pred_measurable μ u f base v) (pred_measurable μ u f b (base+v))
    (pred_measurable μ u f (base+b) v) (row_parity μ u f base b v)
  rw [hρA] at hSmall
  have hW := finrank_plane_le base b
  have hE₁ := good_row μ u hu f hr hErg hPair hb hBase hv hW hSmall
  have hE₂ := good_row μ u hu f hr hErg hPair hb' hB hv' hW hSmall
  have hE₃ := good_row μ u hu f hr hErg hPair hSum hABW hv hW hSmall
  change μ.real ((R ∆ R₂) ∆ R₃) ≤ _ at hError
  rw [← hρR] at hError
  refine ⟨R, hR, hNear, hError.trans ?_⟩
  rw [hρA]
  exact (add_le_add (add_le_add hE₁ hE₂) hE₃).trans_eq (by ring)

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantStep
