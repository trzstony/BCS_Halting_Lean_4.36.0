module

public import Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeLists
public import Papers.LowTotalDegree.BCSHalting.TracialRoundedGateOperator
import Mathlib.Tactic

/-! Use the concrete two-round operator as the finite-list gate operation.
A lift is required simultaneously for arbitrary varying gate sequences. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConcreteGateTransfer

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryLinearElementary
open BinarySpanTransport CorrectedCodeMatrixAction CorrectedCodeRootAction
open TracialCenterInvariantL2 TracialUnitaryQuotient TracialBLRModule
open TracialInvariantSignCorrection FiniteModuleExtraction
open TracialFiniteCodeLists TracialRoundedGateOperator
open FiniteGateActionLaws FiniteGateGerms FiniteCircuitGates

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : Columns (I := I))
local notation "Free" => FreeAlgebra (ZMod 2) FourRelatorCompiler.Generator
local notation "U[" i "]" => unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ)

set_option maxHeartbeats 2500000 in
-- Bind the raw representative map to the exact elementary-root operation.
def concreteGates (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (T : ℕ → Wang.TileSet)
    (D : Spec dim Ω Z (Code dim Ω Z φ hPres hCard))
    (hCode : D.code = signCode dim Ω Z φ hPres hCard i)
    (ι : gateSubring (Ω : Filter ℕ) (fun k => gateValues (T k)) →+* A)
    (Q : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (transport : Seqs dim) (hTransport : TracialUnitaryQuotient.q Ω dim transport = φ (binaryGL Q))
    (unitAt : ∀ k, Free → U[k])
    (hUnit : ∀ a : ∀ k, Gate (T k),
      TracialUnitaryQuotient.q Ω dim (fun k => unitAt k (a k).val) =
        φ (root i j hij (ι (gateGerm Ω T a)))) :
    D.RoundedGates T where
  op k g x := roundedGate dim Z k (transport k) (unitAt k g) x
  limitOp := (representation (modelRoots dim Ω Z φ hPres hCard)).comp ι
  point_op := by
    intro g x c hx
    let a := ι (gateGerm Ω T g)
    let M := representation (modelRoots dim Ω Z φ hPres hCard)
    have hc (z : Code dim Ω Z φ hPres hCard) :
        D.code (Multiplicative.ofAdd z) = signAt dim Ω Z φ hPres hCard i z :=
      DFunLike.congr_fun hCode (Multiplicative.ofAdd z)
    have hPt := roundedGate_limit dim Ω Z φ hPres hCard hij a c
      Q hQ transport (fun k => unitAt k (g k).val) hTransport (hUnit g) x (hx.trans (hc c))
    exact hPt.trans (hc (M a c)).symm


omit [CharP A 2] in
theorem root_identity_kills (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (a : A) (h : φ (root i j hij a) = 1) :
    representation (modelRoots dim Ω Z φ hPres hCard) a = 0 := by
  apply representation_kill (modelRoots dim Ω Z φ hPres hCard) (i := i) (j := j) a hij
  intro x
  change (roots (action dim Ω Z φ hPres) hCard).act i j a x = x
  rw [roots_apply _ _ i j hij]
  apply Additive.toMul.injective
  change (action dim Ω Z φ hPres (root i j hij a) (Additive.ofMul x.toMul)).toMul = x.toMul
  rw [action_sign]
  apply Subtype.ext
  change φ (root i j hij a) * x.toMul.val * (φ (root i j hij a))⁻¹ = x.toMul.val
  rw [h, one_mul, inv_one, mul_one]

omit [CharP A 2] in
theorem changed_sign_detects (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (a : A) (c : Code dim Ω Z φ hPres hCard)
    (h : let s := signAt dim Ω Z φ hPres hCard j c
      conjugateSign dim Ω Z φ hPres (root i j hij a) s ≠ s) :
    representation (modelRoots dim Ω Z φ hPres hCard) a ≠ 0 := by
  apply representation_detect (modelRoots dim Ω Z φ hPres hCard) (i := i) (j := j) a c hij
  intro he
  apply h
  change (roots (action dim Ω Z φ hPres) hCard).act i j a (c.val j) = c.val j at he
  rw [roots_apply _ _ i j hij] at he
  exact congrArg Additive.toMul he

set_option maxHeartbeats 1400000 in
-- The transfer conclusion uses only the actual relation and detection roots in the action.
theorem eventually_periodic_of_rounded_gates
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {i j : I} (hij : i ≠ j) (T : ℕ → Wang.TileSet)
    (D : Spec dim Ω Z (Code dim Ω Z φ hPres hCard))
    (hCode : D.code = signCode dim Ω Z φ hPres hCard i)
    (ι : gateSubring (Ω : Filter ℕ) (fun k => gateValues (T k)) →+* A)
    (Q : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (transport : Seqs dim) (hTransport : TracialUnitaryQuotient.q Ω dim transport = φ (binaryGL Q))
    (unitAt : ∀ k, Free → U[k])
    (hUnit : ∀ a : ∀ k, Gate (T k),
      TracialUnitaryQuotient.q Ω dim (fun k => unitAt k (a k).val) =
        φ (root i j hij (ι (gateGerm Ω T a))))
    (hKill : ∀ z, φ (root i j hij (ι (gateGerm Ω T (equationGate T z)))) = 1)
    (c : Code dim Ω Z φ hPres hCard)
    (hDetect : let s := signAt dim Ω Z φ hPres hCard j c
      conjugateSign dim Ω Z φ hPres (root i j hij (ι (gateGerm Ω T (witnessGate T)))) s ≠ s) :
    ∀ᶠ k in (Ω : Filter ℕ), Wang.HasDoublyPeriodicTiling (T k) := by
  let G := concreteGates dim Ω Z φ hPres hCard hij T D hCode ι Q hQ
    transport hTransport unitAt hUnit
  apply D.eventually_periodic hd G
  · intro z
    exact root_identity_kills dim Ω Z φ hPres hCard hij _ (hKill z)
  · exact changed_sign_detects dim Ω Z φ hPres hCard hij _ c hDetect

end Papers.LowTotalDegree.BCSHalting.TracialConcreteGateTransfer
