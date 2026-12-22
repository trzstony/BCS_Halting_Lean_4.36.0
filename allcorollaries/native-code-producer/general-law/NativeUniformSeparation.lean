import NativeBasisParametricRound
import NativeBasisParametricTransfer
import NativeUniformSeparationCore
import UniformSeparation

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1750000
set_option maxRecDepth 3500
open scoped Topology BigOperators Matrix.Norms.Frobenius

/-! Uniform absolute separation for the selected-basis joint
presentation. Native laws are not identified with the default law:
we round using the native law, compare rounded defects by the
basis-transfer bounds, and only then apply the periodic transfer. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Filter Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY.Weighted
open HaltingLCS.NativeBasisParametricFive HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCSExtendTable (Table)
open HaltingLCS.LiteralTests (Root markerPair)
open SlofstraSixRows (hsDistance)
open CVYBase (hsSq_nonneg)

noncomputable section

structure NativeLiteralLaw (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  registry : PairRegistry T r hr
  bases : Bases T
  rational : ∀ q, HasRationalMass (registry.law q)
  literal : Trial bases r hr → Word (PublicName registry)
  interpret : ∀ a, rename (publicInterpret registry) (literal a) = word bases r hr a
  load : ∀ q j, publicLoad registry bases literal (.inr ⟨q,j⟩) ≤ 10 * (registry.law q j).toReal
  markIndex : Fin (registry.width (markerPair r hr))
  markLabel : registry.label (markerPair r hr) markIndex =
    LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)
  markMass : (1/4 : ℝ) ≤ (registry.law (markerPair r hr) markIndex).toReal

structure NativeMarkedBody (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  law : NativeLiteralLaw T r hr marks
  dim : ℕ
  dim_pos : 0 < dim
  assign : JointName law.registry → unitary (Matrix (Fin dim) (Fin dim) ℂ)
  marker : 1/2 ≤ hsDistance (assign (.inl (.inr ⟨markerPair r hr,law.markIndex⟩))) 1

structure NativeNonperiodicWitness (r : ℕ) (hr : 4 < r) where
  tiles : Wang.TileSet
  marks : Finset (Fin tiles.length)
  nonperiodic : ¬ HasDesignatedPeriodicTiling tiles marks
  body : NativeMarkedBody tiles r hr marks

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}

def NativeMarkedBody.defect (b : NativeMarkedBody T r hr marks) : ℝ :=
  jointMean b.law.registry b.law.bases b.law.rational b.law.literal b.assign

theorem NativeMarkedBody.defect_nonneg (b : NativeMarkedBody T r hr marks) : 0 ≤ b.defect := by
  unfold NativeMarkedBody.defect
  rw [jointMean_eq]
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (Rat.cast_nonneg.mpr (jointWeight_pos b.law.registry b.law.bases b.law.rational a).le)
    (hsSq_nonneg _)

def nativeWitnessDefect (w : NativeNonperiodicWitness r hr) : ℝ := w.body.defect

theorem nativeWitnessDefect_nonneg (w : NativeNonperiodicWitness r hr) :
    0 ≤ nativeWitnessDefect w :=
  w.body.defect_nonneg

def nativeWitnessTable (w : NativeNonperiodicWitness r hr) :
    Table r → unitary (Matrix (Fin w.body.dim) (Fin w.body.dim) ℂ) :=
  tableAssignment w.body.law.registry w.body.assign

def nativeWitnessLift (w : NativeNonperiodicWitness r hr) :
    LiteralTests.JN w.tiles r hr w.marks → unitary (Matrix (Fin w.body.dim) (Fin w.body.dim) ℂ) :=
  NativeBasisParametricAnalytic.liftTable w.tiles r hr (nativeWitnessTable w) w.marks

/-- Round the actual native weak solutions, and then transport only
the rounded means to the default analytic realization. -/
theorem rounded_native_witnesses {ω : Filter ℕ}
    (w : ℕ → NativeNonperiodicWitness r hr)
    (hWeak : Tendsto (nativeWitnessDefect ∘ w) ω (𝓝 0)) :
    ∃ π : ∀ i, LiteralTests.PairRepr (D := Fin (w i).body.dim) (w i).tiles r hr,
      Tendsto (fun i => LiteralTests.rootMean (w i).tiles r hr (w i).marks (nativeWitnessLift (w i)) (π i))
        ω (𝓝 0) ∧
      Tendsto (fun i => max 0
        (1 / 4 - hsDistance (LiteralTests.replacedMarker (w i).tiles r hr (w i).marks (π i)) 1 ^ 2))
        ω (𝓝 0) := by
  classical
  have hpoint (i : ℕ) := by
    let b := (w i).body
    letI : Nonempty (Fin b.dim) := ⟨⟨0,b.dim_pos⟩⟩
    exact round_parametric_roots b.law.registry b.law.bases b.law.rational b.law.literal b.assign
      b.law.interpret b.law.load (w i).marks b.law.markIndex b.law.markLabel b.law.markMass
  choose π hπ using hpoint
  let ρ (i : ℕ) : LiteralTests.PairRepr (D := Fin (w i).body.dim) (w i).tiles r hr :=
    analysisRepr (w i).body.law.registry (π i)
  let C := LiteralTests.pairLossConstant r hr
  have hNN (i : ℕ) : 0 ≤ NativeBasisParametricAnalytic.rootMean (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases := by
    let : Nonempty (Fin (w i).body.dim) := ⟨⟨0,(w i).body.dim_pos⟩⟩
    exact NativeBasisParametricAnalytic.rootMean_nonneg (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases
  have hNative : Tendsto (fun i => NativeBasisParametricAnalytic.rootMean (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases) ω (𝓝 0) := by
    refine squeeze_zero hNN (fun i => (hπ i).1) ?_
    simpa only [Function.comp_apply, nativeWitnessDefect, NativeMarkedBody.defect, C, mul_zero] using
      hWeak.const_mul (4 + 100 * Fintype.card (Root r hr) * C)
  refine ⟨ρ, ?_, ?_⟩
  · exact NativeBasisParametricAnalytic.default_mean_tendsto r hr ω
      (fun i => (w i).tiles) (fun i => (w i).body.dim) (fun i => (w i).body.dim_pos)
      (fun i => nativeWitnessTable (w i)) ρ (fun i => (w i).body.law.bases)
      (fun i => (w i).marks) hNative
  · let X (i : ℕ) := (w i).body.assign (.inl (.inr ⟨markerPair r hr, (w i).body.law.markIndex⟩))
    let Y (i : ℕ) := LiteralTests.replacedMarker (w i).tiles r hr (w i).marks (ρ i)
    apply marker_deficit_of_sq_approximation ω (fun i => (w i).body.dim) X Y
      (fun i => (4 * C) * nativeWitnessDefect (w i))
    · simpa only [Function.comp_apply, mul_zero] using hWeak.const_mul (4 * C)
    · exact fun i => (hπ i).2
    · exact Eventually.of_forall fun i => (w i).body.marker

theorem no_native_sequence_of_rounded_periodic
    (Ω : Ultrafilter ℕ) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ¬ ∃ seq : ℕ → NativeNonperiodicWitness r hr,
      Tendsto (nativeWitnessDefect ∘ seq) (Ω : Filter ℕ) (𝓝 0) := by
  rintro ⟨w,hw⟩
  obtain ⟨π,hMean,hMark⟩ := rounded_native_witnesses w hw
  have he := hPeriodic Ω (fun i => (w i).tiles) (fun i => (w i).marks)
    (fun i => (w i).body.dim) (fun i => nativeWitnessLift (w i)) π
    (fun i => (w i).body.dim_pos) hMean hΩ hRank hMark
  obtain ⟨i,hi⟩ := he.exists
  exact (w i).nonperiodic hi

/-- One absolute constant works for all nonperiodic marked tile
inputs, all compatible native laws and all finite dimensions. -/
theorem uniform_native_separation (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : NativeNonperiodicWitness r hr, δ ≤ nativeWitnessDefect w := by
  let Ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hΩ : (Ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  exact LiteralTests.uniform_separation_of_no_refined_sequence nativeWitnessDefect
    nativeWitnessDefect_nonneg (Ω : Filter ℕ) hΩ
    (no_native_sequence_of_rounded_periodic Ω hΩ hRank hPeriodic)

theorem uniform_native_nonhalting_separation (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ b : NativeMarkedBody (compiledTiles M input) r hr (compiledMarks M input), δ ≤ b.defect := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_separation hRank hPeriodic
  refine ⟨δ,hδ,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn b
  exact hSep ⟨compiledTiles M input,compiledMarks M input,
    fun hp => hn ((halts_iff_designated_tiling M input).mpr hp),b⟩

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.rounded_native_witnesses
#print axioms HaltingLCS.NativeBasisParametricJoint.no_native_sequence_of_rounded_periodic
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonhalting_separation
