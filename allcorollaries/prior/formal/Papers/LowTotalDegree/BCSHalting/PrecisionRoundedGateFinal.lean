module

public import Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateReplay
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic
public import Papers.LowTotalDegree.BCSHalting.TracialConcreteGateTransfer
public import Papers.LowTotalDegree.BCSHalting.TracialConcreteListSpec
public import Papers.LowTotalDegree.BCSHalting.TracialFixedColumnProjection
public import Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm
import Mathlib.Tactic

/-! Final transfer from the exact selected tests, finite rounded signs,
and the surviving detector covariance. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateFinal

open Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction FiniteMatrixSpecialization
open TracialUnitaryQuotient PrecisionRoundedGateReplay PrecisionFiniteCircuitGerms
open CenterSignRounding BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanTransport
open TracialCenterInvariantL2 TracialBLRModule TracialFiniteCodeLists
open TracialInvariantSignCorrection TracialConcreteGateTransfer
open FiniteGateActionLaws FiniteModuleExtraction
open TracialBinaryOrbit TracialBinaryCode TracialCenterHammingMetric BinaryCoordinateStabilizer

variable (Ω : Ultrafilter ℕ) (T : ℕ → Wang.TileSet)

local notation "B" => gateRing Ω T

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP (Ω : Filter ℕ) B

theorem equationGate_coe (z : Fin 4) :
    gateRingEmbedding T Ω (gateGerm Ω T (equationGate T z)) =
      (⟨(fun k => (FourRelatorCompiler.equations (T k) z).polynomial),
        PrecisionGermGates.relation_mem _ _ _ z⟩ : B) :=
  Subtype.ext (gateRingEmbedding_val T Ω (equationGate T z))

theorem witnessGate_coe :
    gateRingEmbedding T Ω (gateGerm Ω T (witnessGate T)) =
      PrecisionConstantGerm.constantCoeff (Ω : Filter ℕ)
        (fun k z => FourRelatorCompiler.equations (T k) z)
        (fun _ : ℕ => FourRelatorCompiler.witness) FourRelatorCompiler.witness.polynomial :=
  Subtype.ext (gateRingEmbedding_val T Ω (witnessGate T))

variable (dim : ℕ → ℕ)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z
local notation "G" => elementary I B
local notation "EL" => ElementaryGermAction.EL (n := I) (Ω : Filter ℕ) B
local notation "F" => GroupQuotient (Ω : Filter ℕ) dim
local notation "U[" k "]" => unitary (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : Columns (I := I))

set_option maxHeartbeats 2000000 in
-- Detection is obtained by cancelling the second-column sign in the
-- surviving covariance, not by assuming a nonzero ring action.
theorem detects_of_covariance
    (φ : G →* F) (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (b : B) (c : Code dim Ω Z φ hPres hCard)
    (z₂ w : S) (hz : signAt dim Ω Z φ hPres hCard j c = z₂) (hw : w.val ≠ 1)
    (hCov : φ (root i j hij b) * z₂.val * (φ (root i j hij b))⁻¹ = z₂.val * w.val) :
    let s := signAt dim Ω Z φ hPres hCard j c
    conjugateSign dim Ω Z φ hPres (root i j hij b) s ≠ s := by
  dsimp only
  rw [hz]
  intro he
  have h := congrArg Subtype.val he
  change φ (root i j hij b) * z₂.val * (φ (root i j hij b))⁻¹ = z₂.val at h
  apply hw
  exact mul_left_cancel (by simpa only [mul_one] using hCov.symm.trans h)

theorem fixed_of_root_fixed
    (φ : G →* F) (i : I) (z : S)
    (hRoot : ∀ p q (hpq : p ≠ q), i ≠ q → ∀ a : B,
      φ (root p q hpq a) * z.val * (φ (root p q hpq a))⁻¹ = z.val) :
    Fixed dim Ω Z φ e[i] z := by
  intro g hg
  rw [line_fixColumn] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨p, q, hpq, hiq, a, rfl⟩
    exact hRoot p q hpq hiq a
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, _root_.mul_inv_rev]
    calc
      _ = φ x * (φ y * z.val * (φ y)⁻¹) * (φ x)⁻¹ := by simp only [mul_assoc]
      _ = z.val := by rwa [hy]
  | inv x _ hx =>
    rw [map_inv, inv_inv]
    have he := congrArg (fun u : F => (φ x)⁻¹ * u * φ x) hx
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using he.symm

set_option maxHeartbeats 1500000 in
-- The zero BLR defect follows from the literal selected binary covariance.
theorem zero_defect_of_covariance
    (φ : G →* F) (hPres : PreservesSigns dim Ω Z φ)
    {i j : I} (z₁ z₂ : S) (hFixed : Fixed dim Ω Z φ e[i] z₁)
    (Q Qsum : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (hSum : linearOfUnit Qsum e[i] = e[i] + e[j])
    (hZ₂ : conjugateSign dim Ω Z φ hPres (binaryGL Q) z₁ = z₂)
    (hZsum : conjugateSign dim Ω Z φ hPres (binaryGL Qsum) z₁ = z₁ * z₂) :
    defect dim Ω Z φ hPres (basis_ne_zero i) z₁ e[i] e[j] = 0 := by
  rw [defect, orbit_base dim Ω Z φ hPres (basis_ne_zero i) z₁ hFixed,
    orbit_of_transport dim Ω Z φ hPres (basis_ne_zero i) z₁ hFixed Q hQ,
    orbit_of_transport dim Ω Z φ hPres (basis_ne_zero i) z₁ hFixed Qsum hSum,
    hZ₂, hZsum, hamming_eq_sq, sub_self, norm_zero]
  norm_num

set_option maxHeartbeats 1600000 in
-- One exact two-column identity yields a codeword, with the transported
-- second-column sign as its corresponding value.
theorem exists_detecting_codeword
    (φ : G →* F) (hPres : PreservesSigns dim Ω Z φ)
    (hCard : 4 ≤ Fintype.card I) (hd : ∀ᶠ k in (Ω : Filter ℕ), 0 < dim k)
    {i j : I} (z₁ z₂ : S) (hFixed : Fixed dim Ω Z φ e[i] z₁)
    (hIndep : LinearIndependent (ZMod 2) ![e[i], e[j]])
    (hZero : defect dim Ω Z φ hPres (basis_ne_zero i) z₁ e[i] e[j] = 0)
    (Q : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (hZ₂ : conjugateSign dim Ω Z φ hPres (binaryGL Q) z₁ = z₂) :
    ∃ c : Code dim Ω Z φ hPres hCard,
      signAt dim Ω Z φ hPres hCard i c = z₁ ∧
      signAt dim Ω Z φ hPres hCard j c = z₂ := by
  have hAdd := exact_code_of_zero_defect dim Ω Z φ hPres hd (basis_ne_zero i)
    z₁ hFixed hIndep hZero
  let c := codeOfSign dim Ω Z φ hPres hCard i z₁ hFixed hAdd
  have hc : signAt dim Ω Z φ hPres hCard i c = z₁ :=
    signAt_codeOfSign dim Ω Z φ hPres hCard i z₁ hFixed hAdd
  refine ⟨c, hc, ?_⟩
  have hx := orbit_signAt dim Ω Z φ hPres hCard i c e[j]
  rw [extend_basis, hc,
    orbit_of_transport dim Ω Z φ hPres (basis_ne_zero i) z₁ hFixed Q hQ, hZ₂] at hx
  exact hx.symm

set_option maxHeartbeats 3300000 in
-- The varying raw gate root is read from the same coordinate tests as the action.
theorem eventually_periodic_of_replayed_gates
    (read : ∀ k, (Matrix I I A)ˣ → U[k]) (ρ : EL →* F)
    (repr : B → ℕ → A) (hRepr : ∀ b, (repr b : Germ (Ω : Filter ℕ) A) = b.val)
    (hRoot : ∀ a : ElementaryGermAction.Root (Ω : Filter ℕ) B I,
      ρ (ElementaryGermAction.root (Ω : Filter ℕ) B a) =
        TracialUnitaryQuotient.q Ω dim (fun k => read k
          (ElementaryGermAction.generator (Ω : Filter ℕ) B repr a k)))
    (hPres : PreservesSigns dim Ω Z (manuscriptAction Ω dim B ρ))
    (hCard : 4 ≤ Fintype.card I) (hd : ∀ᶠ k in (Ω : Filter ℕ), 0 < dim k)
    {i j : I} (hij : i ≠ j)
    (D : Spec dim Ω Z (Code dim Ω Z (manuscriptAction Ω dim B ρ) hPres hCard))
    (hCode : D.code = signCode dim Ω Z (manuscriptAction Ω dim B ρ) hPres hCard i)
    (Q : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (transport : Seqs dim)
    (hTransport : TracialUnitaryQuotient.q Ω dim transport =
      manuscriptAction Ω dim B ρ (binaryGL Q))
    (hKill : ∀ z, ρ (ElementaryGermAction.root (Ω : Filter ℕ) B
      (⟨(i, j), hij⟩, gateRingEmbedding T Ω (gateGerm Ω T (equationGate T z)))) = 1)
    (c : Code dim Ω Z (manuscriptAction Ω dim B ρ) hPres hCard)
    (z₂ w : S) (hz : signAt dim Ω Z (manuscriptAction Ω dim B ρ) hPres hCard j c = z₂)
    (hw : w.val ≠ 1)
    (hCov : let u := ρ (ElementaryGermAction.root (Ω : Filter ℕ) B
      (⟨(i, j), hij⟩, gateRingEmbedding T Ω (gateGerm Ω T (witnessGate T))))
      u * z₂.val * u⁻¹ = z₂.val * w.val) :
    ∀ᶠ k in (Ω : Filter ℕ), Wang.HasDoublyPeriodicTiling (T k) := by
  let φ := manuscriptAction Ω dim B ρ
  let emb := gateRingEmbedding T Ω
  refine eventually_periodic_of_rounded_gates dim Ω Z φ hPres hCard hd hij T D hCode emb
    Q hQ transport hTransport (fun k a => read k (transvectionUnit i j hij a)) ?_ ?_ c ?_
  · intro a
    exact varying_gate_root_lift Ω dim T read ρ repr hRepr hRoot hij a
  · intro z
    exact (manuscriptAction_root Ω dim B ρ hij _).trans (hKill z)
  · apply detects_of_covariance Ω T dim Z φ hPres hCard hij _ c z₂ w hz hw
    dsimp only at hCov
    simpa only [φ, manuscriptAction_root] using hCov

end Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateFinal
