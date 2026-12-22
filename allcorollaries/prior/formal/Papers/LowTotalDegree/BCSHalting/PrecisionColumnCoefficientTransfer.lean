module

public import Papers.LowTotalDegree.BCSHalting.CornerCoefficientTestLift
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnGerm
public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayConstantColumn
public import Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
public import Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateProjection
import Mathlib.Tactic

/-! The original finite P₁ SOS lists control the growing first-column
roots on internal coefficient-box contractions. For the projection
argument, no relative commutant or ambient center identification is assumed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent PrecisionColumnGerm
open PrecisionCircuitAction PrecisionCanonicalCenterRoots PrecisionFiniteCompiler
open PrecisionRoundedGateReplay PrecisionReplayConstantColumn
open PrecisionColumnLocal CenterSignRounding UniformWordProjections
open TracialCenterMeanCoefficients TracialMatrixQuotient TracialQuotientAction
open TracialBoundedClosure EJPOneProjection MatrixSOSKazhdanInputs
open TracialCenterInvariantL2 TracialHilbertAction HilbertSubgroupProjection
open TracialFiniteCodeDefect EJPrecisionBounds
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y H : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A s)

abbrev tiles := fun k => TableauPeriodicRules.compile M₀ (a k).input
local notation "l" => (Ω : Filter ℕ)
local notation "B" => gateRing l (tiles a)
local notation "d" => PrecisionColumnGerm.dim a l A s C
local notation "Idx" => Fin (n + 1 + 3)

def actionOnGerms := manuscriptAction l d B C.action
def constantInclusion := includeConstant l (tiles a) Idx

omit [∀ i, Fintype (Y i)] in
theorem exists_tests_of_coefficient_box
    (Z : ∀ i, Atoms (H i) (Fin (d i)))
    (V : BSeq d) (hV : ∀ i, coefficientBox d Z i (V.val i)) :
    ∃ X : ∀ i, Test (Qc a l A s C i),
      ∀ i, V.val i = CornerCoordinateMatrix.coords (C.coords i) (X i).val := by
  have ht (i : ℕ) : ∃ X : Test (Qc a l A s C i),
      CornerCoordinateMatrix.coords (C.coords i) X.val = V.val i := by
    obtain ⟨g, hg, hForm⟩ := hV i
    exact CornerCoefficientTestLift.exists_coefficient_test (C.coords i) (Z i) g hg _ hForm
  choose X hX using ht
  exact ⟨X, fun i => (hX i).symm⟩

set_option maxHeartbeats 3500000 in
-- The fixed finite alphabet and the full column occur in the very same selected action.
theorem coefficient_box_transfer
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (V : BSeq d)
    (hV : ∀ i, coefficientBox d Z i (V.val i))
    (hFixed : ∀ g ∈ (ColumnZero n).map (constantInclusion a Ω),
      exactAction d l (actionOnGerms a Ω A s C) g (q d l V) = q d l V) :
    ∀ g ∈ fixColumn (A := B) (0 : Idx),
      exactAction d l (actionOnGerms a Ω A s C) g (q d l V) = q d l V := by
  obtain ⟨X, hX⟩ := exists_tests_of_coefficient_box a Ω A s C Z V hV
  have hLetters (t : POneLetter (n + 1)) :
      Fix a l A s C (ElementaryGermAction.root l B (constantRoot n l (f a) w t.val))
        (q d l V) := by
    let g := constantInclusion a Ω (columnGenerator n t).val
    have hmem : g ∈ (ColumnZero n).map (constantInclusion a Ω) :=
      ⟨(columnGenerator n t).val, (columnGenerator n t).property, rfl⟩
    have ht := hFixed g hmem
    change inner (embedUnits d l (C.action
      ((Subgroup.inclusion (elementary_eq (I := Idx) (R := B)).le) g))) (q d l V) = _ at ht
    rw [show g = includeConstant l (tiles a) Idx (columnGenerator n t).val from rfl,
      includeConstant_columnGenerator l (tiles a) n t] at ht
    exact ht
  let α := exactAction d l (actionOnGerms a Ω A s C)
  let v := q d l V
  intro x hx
  change α x v = v
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, hj, z, rfl⟩ := hg
    let r : R l (n + 1) (f a) w := (⟨(i, j), hij⟩, z)
    have h₀ := fixed_germ_column a l A s C X V hX hk hp hn ρ hρ hρ₀ hLetters r hj.symm
    have hr : manuscriptAction l d (S l (f a) w) C.action (root i j hij z) =
        C.action (ElementaryGermAction.root l (S l (f a) w) r) :=
      manuscriptAction_root l d (S l (f a) w) C.action hij z
    change inner (embedUnits d l
      (manuscriptAction l d (S l (f a) w) C.action (root i j hij z))) v = v
    rw [hr]
    exact h₀
  | one => rw [map_one]; rfl
  | mul x y _ _ hx hy =>
    rw [map_mul]
    change α x (α y v) = v
    rw [hy, hx]
  | inv x _ hx =>
    rw [map_inv]
    have he := congrArg (fun z => (α x)⁻¹ z) hx
    change (α x).symm (α x v) = _ at he
    simpa only [RingEquiv.symm_apply_apply] using he.symm

set_option maxHeartbeats 2400000 in
-- The local SOS estimate needs no analytic premise beyond the selected
-- local slack and preservation of the actual signs.
theorem selected_projected_sq_bound
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (Z : ∀ i, Atoms (H i) (Fin (d i)))
    (hPres : PreservesSigns d Ω Z (actionOnGerms a Ω A s C))
    (R₀ : Reps d Ω (L := POneLetter (n + 1)) (actionOnGerms a Ω A s C))
    (hGen : ∀ t, R₀.generator t = constantInclusion a Ω (columnGenerator n t).val)
    (u : Signs d Ω Z) :
    ‖signVector d Ω Z u - expectation (tracialIso d Ω (actionOnGerms a Ω A s C))
      (fixColumn (A := B) (0 : Idx)) (signVector d Ω Z u)‖ ^ 2 ≤
      4 * (pOneFactor n : ℝ) ^ 2 * eta Z R₀ hPres u := by
  refine PrecisionRoundedGateProjection.projected_sq_bound_for_defect d Ω Z
    (actionOnGerms a Ω A s C) hΩ hPres n (constantInclusion a Ω) _ ?_ ?_ R₀ hGen u
  · exact map_fixed_column_le l (tiles a) Idx 0
  · intro V _ hV hFixed
    exact coefficient_box_transfer a Ω A s C hk hp hn ρ hρ hρ₀ Z V hV hFixed

end Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
