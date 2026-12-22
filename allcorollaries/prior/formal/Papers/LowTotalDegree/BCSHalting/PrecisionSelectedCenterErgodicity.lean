module

public import Papers.LowTotalDegree.BCSHalting.TracialCornerCenterErgodicity
public import Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm
public import Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent
import Mathlib.Tactic

/-! The same chosen component supplies the literal constant free-ring
generator table for the ergodicity used by the sign correction. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterErgodicity
open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open MatrixSOSKazhdanInputs PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionTableAction PrecisionPolarAction CornerProjectedBudget
open PrecisionCanonicalCenterRoots PrecisionCanonicalCenterWalk PrecisionWorstWords
open PrecisionConstantGerm
open CorrectedCodeMatrixAction PrecisionGermGates PrecisionCircuitAction
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterCornerAtoms
open CornerBasisTransfer CornerWordTransport CornerCoordinateMatrix CornerWordLocalEnvelope
open UniformWordProjections TracialMatrixQuotient TracialQuotientAction TracialHilbertAction
open TracialPolarErgodic TracialCenterInvariantL2 TracialErgodicFromCenterBox
open TracialCenterMeanCoefficients
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedAlmostErgodic
open HilbertSubgroupProjection
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : ∀ i, Y i → J i → Bool)
variable (C : Component a Ω A s)

abbrev dims (i : ℕ) := rank (C.coords i)

def cornerAtoms (i : ℕ) : Atoms (J i) (Fin (dims a Ω A s C i)) :=
  atoms (A i) (s i (C.y i)) (C.coords i)

def constantAction : elementary (Fin (n + 1 + 3)) MatrixMachineWitness.A →*
    TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) (dims a Ω A s C) :=
  C.action.comp (constantEL (Ω : Filter ℕ) (f a) w _)

omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
theorem constant_root_table (j : GenIndex n) :
    ∃ g, constantAction a Ω A s C g = TracialUnitaryQuotient.q (Ω : Filter ℕ)
      (dims a Ω A s C) (fun i => cornerUnitary (C.coords i)
        (C.polar i (genToken n (k a) (f a) w i j))) := by
  let V (i : ℕ) (τ : Token n (f a) w (k a) i) := cornerUnitary (C.coords i) (C.polar i τ)
  obtain ⟨u, hu⟩ := constant_root_matches_table n (Ω : Filter ℕ) (k a)
    (dims a Ω A s C) (f a) w C.germRep C.rep_exact V j
  let g := root u.1.val.1 u.1.val.2 u.1.property (coeff (FreeAlgebra.ι (ZMod 2)) u.2)
  refine ⟨g, ?_⟩
  change C.action (constantEL (Ω : Filter ℕ) (f a) w _ g) = _
  have hg : constantEL (Ω : Filter ℕ) (f a) w _ g =
      ElementaryGermAction.root (Ω : Filter ℕ) (S (Ω : Filter ℕ) (f a) w)
        (constantRoot n (Ω : Filter ℕ) (f a) w u) := by
    apply Subtype.ext
    exact congrArg Subtype.val (constantEL_root (Ω : Filter ℕ) (f a) w _
      u.1.property (coeff (FreeAlgebra.ι (ZMod 2)) u.2))
  rw [hg, C.action_exact]
  exact hu

set_option maxHeartbeats 1400000 in
-- Preserve the actual chosen corner, its signed generator table, and local norm.
omit [∀ i, Nonempty (Y i)] in
theorem constant_ergodic (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hPres : PreservesSigns (dims a Ω A s C) Ω (cornerAtoms a Ω A s C) (constantAction a Ω A s C))
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in (Ω : Filter ℕ), Expands (μ (A i))
      (fun T => boundary (walk a A i) (cutBits T)) c
      (univ.filter (fun j => s i (C.y i) j = true)))
    (hExit : Tendsto (fun i => boundary (walk a A i) (s i (C.y i)) /
      cutMass (μ (A i)) (s i (C.y i))) Ω (𝓝 0)) :
    centerSpace (dims a Ω A s C) Ω (cornerAtoms a Ω A s C) ⊓
      fixed (tracialIso (dims a Ω A s C) Ω (constantAction a Ω A s C)) ⊤ ≤
        ℂ ∙ coeL2 (dims a Ω A s C) Ω 1 := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  let d := dims a Ω A s C
  let Z := cornerAtoms a Ω A s C
  let φ := constantAction a Ω A s C
  apply ergodic_of_box d Ω Z φ hΩ hPres
  rintro x ⟨F, _, hF, rfl⟩ hx
  choose g hg hRep using hF
  let g₀ (i : ℕ) (j : J i) := if s i (C.y i) j then g i j else 0
  have hg₀ (i : ℕ) (j : J i) : |g₀ i j| ≤ 1 := by
    cases h₀ : s i (C.y i) j <;> simp [g₀, h₀, hg i j]
  have hOff (i : ℕ) (j : J i) (hj : s i (C.y i) j = false) : g₀ i j = 0 := by simp [g₀, hj]
  have hCoords (i : ℕ) : F.val i = coords (C.coords i) (form (A i) (g₀ i)) :=
    (hRep i).trans (form_transport_mask (A i) (s i (C.y i)) (C.coords i) (g i))
  have hFixed (u : GenIndex n) :
      inner (embedUnits d (Ω : Filter ℕ) (TracialUnitaryQuotient.q (Ω : Filter ℕ) d
        (fun i => cornerUnitary (C.coords i) (C.polar i (genToken n (k a) (f a) w i u)))))
        (q d (Ω : Filter ℕ) F) = q d (Ω : Filter ℕ) F := by
    obtain ⟨j, hj⟩ := constant_root_table a Ω A s C u
    have hJ := (mem_fixed (tracialIso d Ω φ) ⊤ _).mp hx j (by simp)
    change φ j = _ at hj
    apply TracialConditionalExpectation.coeL2_injective d Ω
    change _ = TracialDenseBounds.dense d Ω F
    rw [← hj]
    exact (action_coe d Ω φ j (q d (Ω : Filter ℕ) F)).symm.trans hJ
  have hTrace (i : ℕ) : 0 < (Q a A s i (C.y i)).trace.re :=
    CornerProjectedBudget.trace_pos (Q a A s) i (C.y i) (hp i) (hn i (C.y i))
  obtain ⟨k, hk, he⟩ := selected_fixed_center_scalar n (k a) (f a) w Ω A
    (fun i => (a i).unitary) (fun i => s i (C.y i)) C.coords C.polar hTrace
    C.err C.err_tends C.polar_err hc hex hExit g₀ hg₀ hOff F hCoords hFixed
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(k : ℂ), ?_⟩
  have hSc : scalarSeq d (fun _ => k) (fun _ => hk) = (k : ℂ) • (1 : BSeq d) := rfl
  change (k : ℂ) • coeL2 d Ω 1 = coeL2 d Ω (q d (Ω : Filter ℕ) F)
  rw [he, hSc, ← TracialConditionalExpectation.coeL2_smul]
  rfl

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterErgodicity
