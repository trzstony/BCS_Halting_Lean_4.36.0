import Papers.LowTotalDegree.BCSHalting.TracialErgodicFromCenterBox
import Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic
import Papers.LowTotalDegree.BCSHalting.CenterCornerAtoms
import ActualSelectedErgodicity

set_option autoImplicit false

/-! Full L² center ergodicity for the actual growing root alphabet.
The only modification to the fixed-list center proof is the verified
varying-section scalarity theorem. -/
namespace HaltingLCS.ActualSelectedBlock
open Papers.LowTotalDegree.BCSHalting
noncomputable section
open Filter Matrix Finset UniformSpace
open TracialMatrixQuotient TracialHilbertAction TracialQuotientAction TracialPolarErgodic
open TracialCenterInvariantL2 TracialCenterMeanCoefficients TracialErgodicFromCenterBox
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterCornerAtoms
open CornerBasisTransfer CornerWordTransport CornerCoordinateMatrix
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration HilbertSubgroupProjection
open WeightedAlmostErgodic
open scoped Topology Matrix.Norms.Frobenius

variable {I J : ℕ → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Ω : Ultrafilter ℕ) (A : ∀ i, Atoms (J i) (I i))
variable (B : ∀ i, Finset (J i))
variable (C : ∀ i, CornerCoordinates (cutProj (A i) (cutBits (B i))))
variable {S : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable {G : Type} [Group G]
variable (U : ∀ i, S i → unitary (Matrix (I i) (I i) ℂ))
variable (V : ∀ i, S i → CornerUnitary (cutProj (A i) (cutBits (B i))))
local notation "d" => (fun i => rank (C i))
local notation "Z" => (fun i => atoms (A i) (cutBits (B i)) (C i))
variable (φ : G →* TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) (fun i => rank (C i)))

set_option maxHeartbeats 1000000 in
-- Control the dependent coordinates of the actual normalized corner.
theorem selected_L2_center_ergodic (hΩ : (Ω : Filter ℕ) ≤ atTop) (hPres : PreservesSigns d Ω Z φ)
    (hB : ∀ i, 0 < (cutProj (A i) (cutBits (B i))).trace.re)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in (Ω : Filter ℕ),
      Expands (μ (A i)) (fun T => boundary (w (A i) (U i)) (cutBits T)) c (B i))
    (hExit : Tendsto (fun i => boundary (w (A i) (U i)) (cutBits (B i)) /
      cutMass (μ (A i)) (cutBits (B i))) Ω (𝓝 0))
    (p : ℕ → ℝ) (hp : Tendsto p Ω (𝓝 0))
    (hpU : ∀ i u, ‖(U i u : Matrix (I i) (I i) ℂ) * cutProj (A i) (cutBits (B i)) -
        (V i u).val‖ / Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ p i)
    (hTable : ∀ u : ∀ i, S i, ∃ g : G, φ g = TracialUnitaryQuotient.q (Ω : Filter ℕ) d
      (fun i => cornerUnitary (C i) (V i (u i)))) :
    centerSpace d Ω Z ⊓ fixed (tracialIso d Ω φ) ⊤ ≤ ℂ ∙ coeL2 d Ω 1 := by
  apply ergodic_of_box d Ω Z φ hΩ hPres
  rintro x ⟨Y, _, hY, rfl⟩ hx
  choose f hf hRep using hY
  let f₀ (i : ℕ) (j : J i) := if j ∈ B i then f i j else 0
  have hf₀ (i : ℕ) (j : J i) : |f₀ i j| ≤ 1 := by
    by_cases hj : j ∈ B i <;> simp [f₀, hj, hf i j]
  have hOff (i : ℕ) (j : J i) (hj : j ∉ B i) : f₀ i j = 0 := by simp [f₀, hj]
  have hCoords (i : ℕ) : Y.val i = coords (C i) (form (A i) (f₀ i)) := by
    rw [hRep i, form_transport_mask]
    simp only [f₀, cutBits, decide_eq_true_eq]
  have hFixed (u : ∀ i, S i) :
      inner (embedUnits d (Ω : Filter ℕ)
        (TracialUnitaryQuotient.q (Ω : Filter ℕ) d (fun i => cornerUnitary (C i) (V i (u i)))))
        (q d (Ω : Filter ℕ) Y) = q d (Ω : Filter ℕ) Y := by
    obtain ⟨g, hg⟩ := hTable u
    have hF := (mem_fixed (tracialIso d Ω φ) ⊤ _).mp hx g (by simp)
    apply TracialConditionalExpectation.coeL2_injective d Ω
    change _ = TracialDenseBounds.dense d Ω Y
    rw [← hg]
    have he := action_coe d Ω φ g (q d (Ω : Filter ℕ) Y)
    change _ = _ at he
    exact he.symm.trans hF
  obtain ⟨k, hk, he⟩ := variable_fixed_center_scalar Ω A U B f₀ C V Y hCoords hB hf₀ hOff
    hc hex hExit p hp hpU hFixed
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(k : ℂ), ?_⟩
  have hSc : scalarSeq d (fun _ => k) (fun _ => hk) = (k : ℂ) • (1 : BSeq d) := rfl
  change (k : ℂ) • coeL2 d Ω 1 = coeL2 d Ω (q d (Ω : Filter ℕ) Y)
  rw [he, hSc, ← TracialConditionalExpectation.coeL2_smul]
  rfl

end
end HaltingLCS.ActualSelectedBlock
