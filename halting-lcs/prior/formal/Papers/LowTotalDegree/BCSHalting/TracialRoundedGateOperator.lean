module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRModule
public import Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction
import Mathlib.Tactic

/-! The concrete two-round coordinate gate sign realizes the exact
corrected-code module operator. Representatives may depend on the gate
chosen separately at each index. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialRoundedGateOperator

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryLinearElementary
open BinarySpanTransport CorrectedCodeMatrixAction CorrectedCodeRootAction CorrectedCodeLinearFamily
open TracialCenterInvariantL2 TracialUnitaryQuotient TracialBinaryOrbit TracialBLRModule
open TracialRoundedSignAction TracialFiniteSignLimit

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)
local notation "U[" i "]" => unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ)

def roundedGate (k : ℕ) (transport rootUnit : U[k]) (a : J k → ZMod 2) : J k → ZMod 2 :=
  let b := roundAction dim Z k transport a
  roundAction dim Z k rootUnit b + b

set_option maxHeartbeats 1200000 in
-- Both conditional expectations are actual coordinate roundings.
theorem roundedGate_limit (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (a : A) (c : Code dim Ω Z φ hPres hCard)
    (Q : (Matrix I I (ZMod 2))ˣ) (hQ : linearOfUnit Q e[i] = e[j])
    (transport rootUnit : Seqs dim)
    (hTransport : TracialUnitaryQuotient.q Ω dim transport = φ (binaryGL Q))
    (hRoot : TracialUnitaryQuotient.q Ω dim rootUnit = φ (root i j hij a))
    (x : ∀ k, J k → ZMod 2)
    (hx : point dim Ω Z x = signAt dim Ω Z φ hPres hCard i c) :
    point dim Ω Z (fun k => roundedGate dim Z k (transport k) (rootUnit k) (x k)) =
      signAt dim Ω Z φ hPres hCard i (representation (modelRoots dim Ω Z φ hPres hCard) a c) := by
  let y (k : ℕ) := roundAction dim Z k (transport k) (x k)
  have hY := point_roundAction dim Ω Z φ hPres _ transport hTransport x
  rw [hx, ← action_sign] at hY
  have hQ' := binaryGL_equivariant dim Ω Z φ hPres hCard c.val c.property Q e[i]
  rw [hQ, extend_basis, extend_basis] at hQ'
  have hY' : point dim Ω Z y = signAt dim Ω Z φ hPres hCard j c :=
    hY.trans (congrArg Additive.toMul hQ')
  have hR := point_roundAction dim Ω Z φ hPres _ rootUnit hRoot y
  rw [hY'] at hR
  change point dim Ω Z ((fun k => roundAction dim Z k (rootUnit k) (y k)) + y) = _
  rw [point_mul, hR, hY', signAt_op dim Ω Z φ hPres hCard a c hij]

end Papers.LowTotalDegree.BCSHalting.TracialRoundedGateOperator
