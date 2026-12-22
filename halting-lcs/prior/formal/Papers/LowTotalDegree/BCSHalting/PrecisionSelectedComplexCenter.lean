module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankSigns
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassFixedComplex
import Mathlib.Tactic

/-! The entire center of the actual selected H commutant, not just its
sign subgroup, has the masked coordinate model and is preserved by the
same germ action. Uniform transfer holds for all its complex elements. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComplexCenter

open Turing Filter Matrix Finset CenterSignRounding CenterMarkovBoundary CenterRankClassAlgebra
open CenterMaskedRankModel CenterMaskedInternalRankModel CenterRankClassInternal
open CenterRankClassComplex CenterRankClassFixedComplex LocalCenterNormalizer
open TracialMatrixQuotient TracialQuotientAction TracialCenterMeanCoefficients
open MatrixMachineWitness MatrixSOSKazhdanInputs EJPOneProjection CornerBasisTransfer
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionKilledComponent
open PrecisionSelectedKills
open PrecisionColumnGerm PrecisionColumnCoefficientTransfer PrecisionSelectedCenterErgodicity
open PrecisionHSelected PrecisionHRootConjugation PrecisionSelectedRelativeModel
open PrecisionHNormalization PrecisionSelectedRankSigns
open CornerWordTransport CornerCoordinateMatrix UniformWordProjections
open CenterMarkovNormalized WeightedAlmostErgodic WeightedCutBoundary WeightedCutIteration
open TracialDenseBounds PrecisionCanonicalCenterRoots
open WeightedCutGlobal PrecisionCanonicalCenterWalk
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (n₀ r₀ : ∀ i, J i → ℕ)
variable (T₀ : ∀ i, Model (n₀ i) (r₀ i) ≃⋆ₐ[ℂ]
  Matrix (Fin (N a i)) (Fin (N a i)) ℂ)
variable (s : ∀ i, Y i → J i → Bool)

local notation "l" => (Ω : Filter ℕ)
local notation "A₀" => (CenterRankClassInternal.A (N a) n₀ r₀ T₀)
variable (C : Component a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) n₀ r₀ T₀) s)
local notation "d" => PrecisionColumnGerm.dim a l A₀ s C
local notation "Z₀" => cornerAtoms a Ω A₀ s C
local notation "φg" => actionOnGerms a Ω A₀ s C
local notation "B" => PrecisionRoundedGateReplay.gateRing l (tiles a)
local notation "Idx" => Fin (n + 1 + 3)
local notation "s₀" => (fun i => s i (C.y i))

abbrev leftRank (i : ℕ) (j : Marked (s i (C.y i))) := n₀ i j.val
abbrev rightRank (i : ℕ) (j : Marked (s i (C.y i))) := r₀ i j.val

local notation "L" => leftRank a Ω n₀ r₀ T₀ s C
local notation "R" => rightRank a Ω n₀ r₀ T₀ s C
local notation "T" => rankTransport (N a) n₀ r₀ s₀ T₀ C.coords

theorem box_on_old_atoms (V : BSeq d)
    (hV : ∀ i, coefficientBox d (A d L R T) i (V.val i)) :
    ∀ i, coefficientBox d Z₀ i (V.val i) := by
  intro i
  obtain ⟨g, hg, hF⟩ := hV i
  let f (j : J i) : ℝ := if hj : s i (C.y i) j = true then g ⟨j, hj⟩ else 0
  have hf (j : J i) : |f j| ≤ 1 := by
    by_cases hj : s i (C.y i) j = true
    · simpa only [f, dite_eq_left hj] using hg ⟨j, hj⟩
    · simp [f, hj]
  refine ⟨f, hf, hF.trans ?_⟩
  have he : (fun j : Marked (s i (C.y i)) => f j.val) = g := by
    funext j
    simp only [f, dite_eq_left j.property]
  have hM (i : ℕ) (j : Marked (s i (C.y i))) :
      (A d L R T i).p j = (Z₀ i).p j.val :=
    atom_matches (n₀ i) (r₀ i) (s i (C.y i)) (T₀ i) (C.coords i) j
  have hZ (i : ℕ) (j : J i) (hj : s i (C.y i) j = false) : (Z₀ i).p j = 0 :=
    unmarked_zero (n₀ i) (r₀ i) (s i (C.y i)) (T₀ i) (C.coords i) j hj
  rw [← he]
  exact CenterMaskedSignSubgroup.form_restrict d s₀ Z₀ (A d L R T) hM hZ i f

variable [∀ i, Fintype (Y i)] [∀ i j, NeZero (n₀ i j)] [∀ i j, NeZero (r₀ i j)]
variable (H : ∀ i, HGen n → CornerUnitary
  (cut a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) n₀ r₀ T₀) s C i))

local notation "D" => commutant a l A₀ s C H
local notation "α" => exactAction d l φg

set_option maxHeartbeats 1700000 in
-- The local near and reverse controls are on the same selected H tuple.
omit [∀ i, Fintype (Y i)] [∀ i j, NeZero (n₀ i j)] in
theorem internal_commutant (K : ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ l (𝓝 0))
    (hNear : Near a l A₀ s C H n₀ r₀ T₀ K σ)
    (hRev : Rev a l A₀ s C H n₀ r₀ T₀ σ) :
    HasInternalRankModel d L R T l D :=
  internal_of_up (N a) n₀ r₀ s₀ T₀ C.coords l D
    (mem_commutant_iff_supported a l A₀ s C H n₀ r₀ T₀
      (cut_in_rank a Ω n₀ r₀ T₀ s C) K σ hσ hNear hRev)

set_option maxHeartbeats 1700000 in
-- Use the same two-way action rather than only the action on represented signs.
omit [∀ i j, NeZero (n₀ i j)] [∀ i j, NeZero (r₀ i j)] in
theorem action_preserves_center (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A₀ s C H η)
    (g : CorrectedCodeMatrixAction.elementary Idx B) :
    Set.MapsTo (α g) (centerIn D) (centerIn D) := by
  have hN : ∀ g, Set.MapsTo (α g) D D := by
    intro g
    exact PrecisionHExactNormalization.action_normalizes a l A₀ s C H hk hp η hη hLoc
      ((Subgroup.inclusion PrecisionRoundedGateReplay.elementary_eq.le) g)
  apply maps_center
  · exact hN g
  · intro x hx
    have hh := hN g⁻¹ hx
    rw [map_inv] at hh
    exact hh

set_option maxHeartbeats 2300000 in
-- Pass the same coordinate box to the growing-germ transfer result.
omit [∀ i j, NeZero (r₀ i j)] in
theorem full_center_column_transfer
    (hInt : HasInternalRankModel d L R T l D)
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : ∀ i, Y i → ℝ) (hρ : PrecisionColumnGerm.LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    {x : RingQuotient d l} (hx : x ∈ centerIn D)
    (hFix : ∀ g ∈ (ColumnZero n).map (constantInclusion a Ω), α g x = x) :
    ∀ g ∈ CorrectedCodeMatrixAction.fixColumn (A := B) (0 : Idx), α g x = x := by
  let (i : ℕ) (j : Marked (s i (C.y i))) : NeZero (L i j) :=
    inferInstanceAs (NeZero (n₀ i j.val))
  apply fixed_transfer d Ω φg L R T D hInt _ _ ?_ hx hFix
  intro V hV hVF
  exact coefficient_box_transfer a Ω A₀ s C hk hp hn ρ hρ hρ₀ Z₀ V
    (box_on_old_atoms a Ω n₀ r₀ T₀ s C V hV) hVF

set_option maxHeartbeats 2000000 in
-- The direct walk argument is on the supported real coefficient box.
omit [∀ i j, NeZero (n₀ i j)] [∀ i j, NeZero (r₀ i j)] in
theorem old_box_fixed_scalar (hp : ∀ i, Partition (Q a A₀ s i))
    (hn : ∀ i y, Q a A₀ s i y ≠ 0) {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in l, Expands (μ (A₀ i))
      (fun S => boundary (walk a A₀ i) (cutBits S)) c
      (univ.filter (fun j => s i (C.y i) j = true)))
    (hExit : Tendsto (fun i => boundary (walk a A₀ i) (s i (C.y i)) /
      cutMass (μ (A₀ i)) (s i (C.y i))) l (𝓝 0))
    (V : BSeq d) (hV : ∀ i, coefficientBox d Z₀ i (V.val i))
    (hFix : ∀ g, exactAction d l (constantAction a Ω A₀ s C) g (q d l V) = q d l V) :
    ∃ z : ℂ, q d l V = z • (1 : RingQuotient d l) := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  choose g hg hRep using hV
  let g₀ (i : ℕ) (j : J i) := if s i (C.y i) j then g i j else 0
  have hg₀ (i : ℕ) (j : J i) : |g₀ i j| ≤ 1 := by
    cases h₀ : s i (C.y i) j <;> simp [g₀, h₀, hg i j]
  have hOff (i : ℕ) (j : J i) (hj : s i (C.y i) j = false) : g₀ i j = 0 := by
    simp [g₀, hj]
  have hCoords (i : ℕ) : V.val i = coords (C.coords i) (form (A₀ i) (g₀ i)) :=
    (hRep i).trans (CenterCornerAtoms.form_transport_mask
      (A₀ i) (s i (C.y i)) (C.coords i) (g i))
  have hFixed (u : GenIndex n) :
      inner (embedUnits d l (TracialUnitaryQuotient.q l d
        (fun i => cornerUnitary (C.coords i) (C.polar i (genToken n (k a) (f a) w i u)))))
        (q d l V) = q d l V := by
    obtain ⟨j, hj⟩ := constant_root_table a Ω A₀ s C u
    rw [← hj]
    exact hFix j
  have hTrace (i : ℕ) : 0 < (Q a A₀ s i (C.y i)).trace.re :=
    CornerProjectedBudget.trace_pos (Q a A₀ s) i (C.y i) (hp i) (hn i (C.y i))
  obtain ⟨t, ht, he⟩ := selected_fixed_center_scalar n (k a) (f a) w Ω A₀
    (fun i => (a i).unitary) (fun i => s i (C.y i)) C.coords C.polar hTrace
    C.err C.err_tends C.polar_err hc hex hExit g₀ hg₀ hOff V hCoords hFixed
  exact ⟨(t : ℂ), he⟩

set_option maxHeartbeats 2200000 in
-- Scalarity now concerns all complex central elements on the same corner.
omit [∀ i j, NeZero (r₀ i j)] in
theorem full_center_constant_ergodic
    (hInt : HasInternalRankModel d L R T l D)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in l, Expands (μ (A₀ i))
      (fun S => boundary (walk a A₀ i) (cutBits S)) c
      (univ.filter (fun j => s i (C.y i) j = true)))
    (hExit : Tendsto (fun i => boundary (walk a A₀ i) (s i (C.y i)) /
      cutMass (μ (A₀ i)) (s i (C.y i))) l (𝓝 0))
    {x : RingQuotient d l} (hx : x ∈ centerIn D)
    (hFix : ∀ g, exactAction d l (constantAction a Ω A₀ s C) g x = x) :
    ∃ z : ℂ, x = z • (1 : RingQuotient d l) := by
  let (i : ℕ) (j : Marked (s i (C.y i))) : NeZero (L i j) :=
    inferInstanceAs (NeZero (n₀ i j.val))
  apply scalar_of_fixed d Ω (constantAction a Ω A₀ s C) L R T D hInt ⊤ ?_ hx
    (fun g _ => hFix g)
  intro V hV hVF
  exact old_box_fixed_scalar a Ω n₀ r₀ T₀ s C hp hn hc hex hExit V
    (box_on_old_atoms a Ω n₀ r₀ T₀ s C V hV) (fun g => hVF g (by trivial))

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComplexCenter
