module

public import Papers.LowTotalDegree.BCSHalting.TracialSelectedBinaryEquivariance
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedTokenActions
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedFixedSign
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplayAll
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedMarkAction
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankSigns
import Mathlib.Tactic

/-! The original selected sign tuple has full binary equivariance,
first-column invariance and the marked nontrivial action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedSignBundle

open Turing Filter Matrix Finset CorrectedCodeMatrixAction BinaryLinearElementary
open TracialMatrixQuotient TracialQuotientAction TracialSelectedBinaryEquivariance
open TracialInvariantSignCorrection BinaryCoordinateStabilizer BinaryAdaptedCoordinates
open PrecisionSelectedFixedSign PrecisionReplayConstantColumn PrecisionSelectedTokenActions
open CenterSignRounding CenterMarkovBoundary CenterCornerAtoms CenterRankClassAlgebra
open CenterMaskedRankModel CenterSelectedLocalCommutant
open TracialCenterInvariantL2 TracialCenterSignModule TracialHilbertAction
open TracialUnitaryQuotient HilbertSubgroupProjection
open MatrixMachineWitness MatrixSOSKazhdanInputs EJPOneProjection
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionKilledComponent
open PrecisionCircuitAction MatrixGroupGeneration PrecisionConstantGerm
open PrecisionSelectedKills
open PrecisionColumnGerm PrecisionColumnCoefficientTransfer
open PrecisionSelectedCenterErgodicity PrecisionHSelected PrecisionHRootConjugation
open PrecisionActualComponentSigns PrecisionActualSignCovariance
open PrecisionSelectedRelativeModel PrecisionHNormalization PrecisionSelectedRankSigns
open CornerWordTransport CornerBasisTransfer CornerSelectedCovariance UniformWordProjections
open CenterMarkovNormalized WeightedAlmostErgodic WeightedCutBoundary WeightedCutIteration
open WeightedCutGlobal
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
local notation "v[" t "]" => act a l A₀ s C t

local notation "φ" => actionOnGerms a Ω A₀ s C
local notation "B" => PrecisionRoundedGateReplay.gateRing l (tiles a)
local notation "Idx" => Fin (n + 1 + 3)
local notation "ι₀" => constantInclusion a Ω
local notation "𝒵" => Signs d Ω Z₀

local instance : CharP B 2 := PrecisionGermCharacteristic.subring_charP l B

variable [∀ i, Fintype (Y i)]

structure SignData (hPres : PreservesSigns d Ω Z₀ φ) where
  z : Idx → 𝒵
  covariant : ∀ (L : Matrix.SpecialLinearGroup Idx (ZMod 2)) (v : Columns (I := Idx)),
    conjugateSign d Ω Z₀ φ hPres (binarySL L) (binaryWord d Ω Z₀ z v) =
      binaryWord d Ω Z₀ z (L.toLin' v)
  constantFirst : ∀ g ∈ (ColumnZero n).map ι₀,
    φ g * (z 0).val * (φ g)⁻¹ = (z 0).val
  detected : let g := C.action (ElementaryGermAction.root l (S l (f a) w)
      (killIndex (n + 1), constantCoeff l (f a) w FourRelatorCompiler.witness.polynomial))
    let x := (z (topThree (n + 1) 1)).val
    g * x * g⁻¹ * x ≠ 1

set_option maxHeartbeats 3000000 in
-- Use the selected polars and all basis covariances of this very component.
theorem selected_sign_data
    (hPres : PreservesSigns d Ω Z₀ φ)
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : ∀ i, Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (U : HSign n → TracialUnitaryQuotient.Seqs (N a))
    (hU : ∀ j i y, Commute (U j i : CMat (N a) i) (Q a A₀ s i y))
    (hF : ∀ j, ∃ f : ∀ i, J i → ℝ, U j = TracialCenterSignRounding.signUnits (N a) A₀ f)
    (hCov : let z := fun j => selected a l A₀ s hp C (U j) (hU j)
      ∀ (ij : RootIndex n) j, v[.inl (ij, j)] * z j * (v[.inl (ij, j)])⁻¹ =
        if ij.val.2 = j then z j * z ij.val.1 else z j)
    (hConst : ∀ t : POneLetter (n + 1),
      Commute (v[.inr (.inl t)]) (selected a l A₀ s hp C (U 0) (hU 0)))
    (hMark : let z := selected a l A₀ s hp C (U (topThree (n + 1) 1)) (hU (topThree (n + 1) 1))
      let v := v[.inr (.inr ())]
      v * z * v⁻¹ * z ≠ 1) :
    Nonempty (SignData a Ω n₀ r₀ T₀ s C hPres) := by
  let z (j : HSign n) : 𝒵 :=
    ⟨selected a l A₀ s hp C (U j) (hU j),
      selected_sign_mem a Ω n₀ r₀ T₀ s C hp _ (hU j) (hF j)⟩
  refine ⟨⟨z, ?_, ?_, ?_⟩⟩
  · apply binaryWord_covariant d Ω Z₀ φ hPres z
    intro i j k hij
    let ij : RootIndex n := ⟨(i, j), hij⟩
    have hh := hCov ij k
    rw [act_binary a Ω A₀ s C ij k] at hh
    exact hh
  · have hGen (t : POneLetter (n + 1)) :
        φ (ι₀ (columnGenerator n t).val) * (z 0).val *
          (φ (ι₀ (columnGenerator n t).val))⁻¹ = (z 0).val := by
      have ht := hConst t
      rw [act_column a Ω A₀ s C t] at ht
      change φ (ι₀ (columnGenerator n t).val) * (z 0).val =
        (z 0).val * φ (ι₀ (columnGenerator n t).val) at ht
      rw [ht, mul_assoc, mul_inv_cancel, mul_one]
    have hf := fixed_of_selected_letter_invariance a Ω A₀ s C hk hp hn ρ hρ hρ₀
      Z₀ hPres (z 0) hGen
    intro g hg
    apply hf g
    rw [line_fixColumn]
    exact map_fixed_column_le l (tiles a) Idx 0 hg
  · dsimp only
    rw [← PrecisionSelectedMarkAction.act_mark a Ω A₀ s C]
    exact hMark

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedSignBundle
