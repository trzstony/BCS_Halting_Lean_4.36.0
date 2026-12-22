module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
public import Papers.LowTotalDegree.BCSHalting.TracialCenterCodeSeparation
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic
import Mathlib.Tactic

/-! A selected sign fixed by the literal finite column alphabet is fixed
by the full germ first-column subgroup. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedFixedSign

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionFiniteCompiler PrecisionColumnCoefficientTransfer
open PrecisionRoundedGateReplay CenterSignRounding UniformWordProjections
open TracialCenterMeanCoefficients TracialMatrixQuotient TracialQuotientAction
open EJPOneProjection MatrixSOSKazhdanInputs
open TracialCenterInvariantL2 TracialCenterCodeSeparation TracialBinaryOrbit
open BinaryCoordinateStabilizer BinaryAdaptedCoordinates
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y H : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A s)

local notation "l" => (Ω : Filter ℕ)
local notation "B" => gateRing l (tiles a)
local notation "d" => PrecisionColumnGerm.dim a l A s C
local notation "Idx" => Fin (n + 1 + 3)
local notation "φg" => actionOnGerms a Ω A s C
local notation "ψg" => constantInclusion a Ω

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP l B

set_option maxHeartbeats 3500000 in
-- A finite-letter-fixed sign is fixed by the whole germ column.
theorem fixed_of_selected_letter_invariance
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (z : Signs d Ω Z)
    (hGen : ∀ t : POneLetter (n + 1),
      φg (ψg (columnGenerator n t).val) * z.val * (φg (ψg (columnGenerator n t).val))⁻¹ =
        z.val) :
    Fixed d Ω Z φg (Pi.single (0 : Idx) (1 : ZMod 2)) z := by
  let U := tracialIso d Ω φg
  let x := signVector d Ω Z z
  have hLetters (t : POneLetter (n + 1)) :
      ‖(U.comp ψg) (columnGenerator n t).val x - x‖ ≤ (0 : ℝ) := by
    change ‖U (ψg (columnGenerator n t).val) x - x‖ ≤ 0
    have hz := signVector_conj d Ω Z φg (ψg (columnGenerator n t).val) z hPres
    have he : (⟨_, hPres (ψg (columnGenerator n t).val) z.val z.property⟩ : Signs d Ω Z) = z :=
      Subtype.ext (hGen t)
    have hE : U (ψg (columnGenerator n t).val) x = x :=
      hz.trans (congrArg (signVector d Ω Z) he)
    rw [hE, sub_self, norm_zero]
  have hConst (g : ColumnZero n) : U (ψg g.val) x = x := by
    have hz := column_displacement n (U.comp ψg) x 0 le_rfl hLetters g
    change ‖U (ψg g.val) x - x‖ ≤ _ at hz
    rw [mul_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  obtain ⟨V, _, hV, hv⟩ := sign_in_box d Ω Z z
  have hVq : q d l V = signElement d Ω Z z := by
    apply TracialConditionalExpectation.coeL2_injective d Ω
    exact hv
  have hFix (g) (hg : g ∈ (ColumnZero n).map ψg) :
      exactAction d l φg g (q d l V) = q d l V := by
    obtain ⟨r, hr, rfl⟩ := hg
    rw [hVq, signElement_conj d Ω Z φg _ z hPres]
    apply TracialConditionalExpectation.coeL2_injective d Ω
    exact (signVector_conj d Ω Z φg (ψg r) z hPres).symm.trans (hConst ⟨r, hr⟩)
  intro g hg
  rw [line_fixColumn] at hg
  have he := coefficient_box_transfer a Ω A s C hk hp hn ρ hρ hρ₀ Z V hV hFix g hg
  rw [hVq, signElement_conj d Ω Z φg g z hPres] at he
  exact congrArg Subtype.val (signElement_injective d Ω Z he)

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedFixedSign
