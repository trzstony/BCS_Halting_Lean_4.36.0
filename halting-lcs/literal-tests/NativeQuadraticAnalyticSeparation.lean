import NativeQuadraticAnalyticSequence
import NativeQuadraticAnalyticSelectedQuadraticEndpoint
import UniformSeparation

/-! The actual degree-two uniform separation: the same quadratic registry,
five-family words, and additive ticket law enter both the finite-quotient
construction and the contradiction sequence. The fixed rank is chosen
before the input; all alphabets and finite dimensions may vary. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace HaltingLCS.NativeQuadraticAnalytic

open Filter Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY.Weighted
open HaltingLCS.DesignatedCorner HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open SlofstraSixRows (hsDistance)
open CVYBase (hsSq_nonneg)

noncomputable section

structure QuadraticLiteralLaw (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  registry : PairRegistry (A T) r hr
  bases : Bases (A T) (actualRel T)
  rational : ∀ q, HasRationalMass (registry.law q)
  literal : Trial bases r hr → Word (PublicName registry)
  interpret : ∀ a, rename (publicInterpret registry) (literal a) = word bases r hr a
  load : LoadBound registry bases literal
  markIndex : Fin (registry.width (QuadraticSelected.markerPair r hr))
  markLabel : registry.label (QuadraticSelected.markerPair r hr) markIndex =
    firstInclude (A T) (actualMark T marks)
  markMass : (1/4:ℝ) ≤ (registry.law (QuadraticSelected.markerPair r hr) markIndex).toReal

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}

def publicMarker (law : QuadraticLiteralLaw T r hr marks) : Word (PublicName law.registry) :=
  [(.inr ⟨QuadraticSelected.markerPair r hr,law.markIndex⟩,false)]

def jointMarker (law : QuadraticLiteralLaw T r hr marks) : Word (JointName law.registry) :=
  rename Sum.inl (publicMarker law)

theorem marker_interpret (law : QuadraticLiteralLaw T r hr marks) :
    rename (publicInterpret law.registry) (publicMarker law) =
      relWord (QuadraticSelected.markerPair r hr).val.1
        (QuadraticSelected.markerPair r hr).val.2
        (QuadraticSelected.markerPair r hr).property (actualMark T marks).val := by
  simp only [publicMarker, rename, List.map_cons, List.map_nil, publicInterpret, law.markLabel]
  rfl

theorem jointMarker_length (law : QuadraticLiteralLaw T r hr marks) :
    (jointMarker law).length = 1 := rfl

theorem jointMarker_value {G : Type} [Group G] (law : QuadraticLiteralLaw T r hr marks)
    (f : JointName law.registry → G) :
    value f (jointMarker law) =
      f (.inl (.inr ⟨QuadraticSelected.markerPair r hr,law.markIndex⟩)) := by
  simp [jointMarker, publicMarker, rename, value, HaltingConjugacyWords.eval]

structure QuadraticMarkedBody (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  law : QuadraticLiteralLaw T r hr marks
  dim : ℕ
  dim_pos : 0 < dim
  assign : JointName law.registry → unitary (Matrix (Fin dim) (Fin dim) ℂ)
  marker : 1/2 ≤ hsDistance
    (assign (.inl (.inr ⟨QuadraticSelected.markerPair r hr,law.markIndex⟩))) 1

structure QuadraticNonperiodicWitness (r : ℕ) (hr : 4 < r) where
  tiles : Wang.TileSet
  marks : Finset (Fin tiles.length)
  nonperiodic : ¬ HasDesignatedPeriodicTiling tiles marks
  body : QuadraticMarkedBody tiles r hr marks

def markedDefect (w : QuadraticNonperiodicWitness r hr) : ℝ :=
  let b := w.body
  ticketMean b.law.registry b.law.bases b.law.literal b.law.rational b.assign

theorem markedDefect_nonneg (w : QuadraticNonperiodicWitness r hr) : 0 ≤ markedDefect w := by
  let b := w.body
  exact ticketMean_nonneg b.law.registry b.law.bases b.law.literal b.law.rational b.assign

theorem no_quadratic_sequence
    (Ω : Ultrafilter ℕ) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hRank : 10^(12 : ℕ) ≤ r) :
    ¬ ∃ w : ℕ → QuadraticNonperiodicWitness r hr,
      Tendsto (markedDefect ∘ w) (Ω : Filter ℕ) (𝓝 0) := by
  rintro ⟨w,hWeak⟩
  let tile (i : ℕ) := (w i).tiles
  let mark (i : ℕ) := (w i).marks
  let b (i : ℕ) := (w i).body
  let L (i : ℕ) := (b i).law
  let D (i : ℕ) := (L i).registry
  let B (i : ℕ) := (L i).bases
  let dim (i : ℕ) := (b i).dim
  let f (i : ℕ) := (b i).assign
  let q := QuadraticSelected.markerPair r hr
  obtain ⟨π,hMean,_,hMarker⟩ := round_generic_varying_sequence (Ω : Filter ℕ)
    (fun i => A (tile i)) r hr (fun i => actualRel (tile i)) D B
    (fun i => (L i).literal) (fun i => (L i).rational) dim (fun i => (b i).dim_pos)
    f q (fun i => (L i).markIndex) (fun i => (L i).load) (fun i => (L i).interpret)
    (fun i => (L i).markMass) hWeak (Eventually.of_forall fun i => (b i).marker)
  have hMark' : Tendsto (fun i => max 0 (1/4 -
      hsDistance (rootValue (A (tile i)) r hr (π i) q
        (firstInclude (A (tile i)) (actualMark (tile i) (mark i)))) 1 ^ 2))
        (Ω : Filter ℕ) (𝓝 0) := by
    have he (i : ℕ) : (D i).label q (L i).markIndex =
        firstInclude (A (tile i)) (actualMark (tile i) (mark i)) := (L i).markLabel
    simpa only [he] using hMarker
  have h := QuadraticSelected.rounded_quadratic_periodic Ω tile B mark r hr dim
    (fun i => (b i).dim_pos) (fun i g => f i (.inl (.inl g))) π hMean hΩ hRank hMark'
  obtain ⟨i,hi⟩ := h.exists
  exact (w i).nonperiodic hi

/-- One uniform positive constant, for every actual degree-two law,
every finite dimension and every assignment with visible marked root. -/
theorem uniform_quadratic_separation (hRank : 10^(12 : ℕ) ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w : QuadraticNonperiodicWitness r hr, δ ≤ markedDefect w := by
  let Ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hΩ : (Ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  exact uniform_separation_of_no_refined_sequence markedDefect
    markedDefect_nonneg (Ω : Filter ℕ) hΩ (no_quadratic_sequence Ω hΩ hRank)

theorem quadratic_joint_positive
    (law : QuadraticLiteralLaw T r hr marks) (h : HasDesignatedPeriodicTiling T marks) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : JointName law.registry → G),
      (∀ a : JointTicket law.registry law.bases,
        value f (jointWord law.registry law.bases law.literal a) = 1) ∧
        value f (jointMarker law) ≠ 1 := by
  obtain ⟨Q,hQ,hA,hF,φ,hmark,hrel⟩ := quadratic_model_of_periodic T marks h
  let ψ : BinaryAlgebra (A T) →ₐ[ZMod 2] Q := φ.comp (toWord (A T)).symm.toAlgHom
  have hψ (p : RelatorExpr (A T)) : ψ (wordEval p) = φ p.polynomial := by
    change φ ((toWord (A T)).symm (wordEval p)) = _
    rw [← polynomial_wordEval, AlgEquiv.symm_apply_apply]
  have hKill (a : actualRel T) : ψ a.val.val = 0 := by
    have hspan : actualRel T ≤ LinearMap.ker (ψ.toLinearMap.comp (V1 (A T)).subtype) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change ψ (wordEval p.val) = 0
      rw [hψ]
      exact hrel p.val p.property
    exact hspan a.property
  have hmark' : ψ (actualMark T marks).val ≠ 0 := by
    change ψ (wordEval (NativeQuadratic.markerExpr marks.toList)) ≠ 0
    rwa [hψ]
  apply finite_joint_model law.registry law.bases ψ.toRingHom
    (fun a ha => ?_) law.literal law.interpret (publicMarker law)
    (QuadraticSelected.markerPair r hr) (actualMark T marks) (marker_interpret law) hmark'
  obtain ⟨z,rfl⟩ := ha
  exact hKill z

end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.uniform_quadratic_separation
#print axioms HaltingLCS.NativeQuadraticAnalytic.quadratic_joint_positive
