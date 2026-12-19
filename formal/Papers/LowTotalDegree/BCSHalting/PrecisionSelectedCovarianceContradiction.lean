module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplay
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedTokenActions
import Mathlib.Tactic

/-! Consume the literal covariance of the same selected tokens returned
by component selection, once their restricted operators are identified
as signs in the selected center. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCovarianceContradiction

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionFiniteCompiler PrecisionColumnCoefficientTransfer
open PrecisionActualComponentSigns PrecisionActualSignCovariance PrecisionSelectedTokenActions
open PrecisionConstantGerm PrecisionCircuitAction
open PrecisionSelectedReplay
open PrecisionReplayedComponent (row col)
open PrecisionSelectedReplayAll (row_zero)
open CenterSignRounding UniformWordProjections
open TracialCenterInvariantL2 TracialHilbertAction TracialInvariantSignCorrection
open HilbertSubgroupProjection EJPOneProjection MatrixSOSKazhdanInputs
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
local notation "d" => PrecisionColumnGerm.dim a (Ω : Filter ℕ) A s C
local notation "φg" => actionOnGerms a Ω A s C
local notation "φc" => MonoidHom.comp (actionOnGerms a Ω A s C) (constantInclusion a Ω)
local notation "v[" t "]" => act a (Ω : Filter ℕ) A s C t

set_option maxHeartbeats 3200000 in
-- Match the three actual root transports simultaneously in the selected corner.
theorem impossible_of_selected_token_covariance
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card (HSign n))
    (hErg : centerSpace d Ω Z ⊓ fixed (tracialIso d Ω φc) ⊤ ≤ ℂ ∙ coeL2 d Ω 1)
    (z : HSign n → Signs d Ω Z)
    (hCov : ∀ (ij : RootIndex n) (j : HSign n),
      v[.inl (ij, j)] * (z j).val * (v[.inl (ij, j)])⁻¹ =
        if ij.val.2 = j then (z j).val * (z ij.val.1).val else (z j).val)
    (hConst : ∀ t : POneLetter (n + 1), Commute (v[.inr (.inl t)]) (z 0).val)
    (hMark : let u := C.action (ElementaryGermAction.root l (S l (f a) w)
      (killIndex (n + 1), constantCoeff l (f a) w FourRelatorCompiler.witness.polynomial))
      u * (z (col n)).val * u⁻¹ * (z (col n)).val ≠ 1) :
    False := by
  let ij : RootIndex n := killIndex (n + 1)
  let ji : RootIndex n := ⟨(col n, row n), (killIndex (n + 1)).property.symm⟩
  have h01₀ := hCov ij (row n)
  rw [act_binary, ite_eq_right (show ij.val.2 ≠ row n from ij.property.symm)] at h01₀
  have h01₁ := hCov ij (col n)
  rw [act_binary, ite_eq_left (show ij.val.2 = col n from rfl)] at h01₁
  have h10₀ := hCov ji (row n)
  rw [act_binary, ite_eq_left (show ji.val.2 = row n from rfl)] at h10₀
  have hC (t : POneLetter (n + 1)) :
      φg (constantInclusion a Ω (columnGenerator n t).val) * (z (row n)).val *
        (φg (constantInclusion a Ω (columnGenerator n t).val))⁻¹ = (z (row n)).val := by
    rw [row_zero]
    have ht := (hConst t).eq
    rw [act_column] at ht
    exact mul_inv_eq_iff_eq_mul.mpr ht
  exact impossible_of_selected_center_and_signs a Ω A s C Z hPres hΩ hk hp hn ρ hρ hρ₀ hr
    hErg (z (row n)) (z (col n)) hC (Subtype.ext h01₀) (Subtype.ext h01₁)
    (Subtype.ext h10₀) hMark

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCovarianceContradiction
