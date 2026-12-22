module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedTokenActions
import Mathlib.Tactic

/-! Identify the selected covariance tokens with the actual constant
elementary roots of the same selected action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedMarkAction

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open CorrectedCodeMatrixAction FiniteMatrixSpecialization
open PrecisionCountersequence PrecisionSelectedKills PrecisionKilledComponent
open PrecisionActualSignCovariance PrecisionActualComponentSigns
open PrecisionFiniteCompiler PrecisionConstantGerm PrecisionCircuitAction
open PrecisionTransvectionLists PrecisionGateLists
open PrecisionColumnCoefficientTransfer PrecisionReplayConstantColumn PrecisionRoundedGateReplay
open CenterSignRounding EJPOneProjection MatrixSOSKazhdanInputs
open HaltingGroupWitness (value value_cons value_nil)
open FourRelatorCompiler (witness)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A s)

local notation "l" => (Ω : Filter ℕ)
local notation "B" => gateRing l (tiles a)
local notation "P₀" => S (Ω : Filter ℕ) (f a) w
local notation "d" => PrecisionColumnGerm.dim a (Ω : Filter ℕ) A s C
local notation "Idx" => Fin (n + 1 + 3)
local notation "φg" => actionOnGerms a Ω A s C
local notation "ψg" => constantInclusion a Ω

theorem selected_token_eval (ij : RootIndex n) (p : P)
    (hp : ∀ i, p ∈ PrecisionGateLists.B (f a i) (w i) (k a i)) (i : ℕ) :
    value (pValue (n + 1)) (token a ij p hp i).val =
      transvectionUnit (top (n + 1) ij.val.1) (top (n + 1) ij.val.2)
        ((top (n + 1)).injective.ne ij.property)
        (algebraEquiv.symm (ExecutableFreePolynomial.value p)) := by
  let v := elementaryWord (n + 1) ij p
  have hw : value (pValue (n + 1)) (canonicalP (n + 1) v) =
      value (pValue (n + 1)) v := congrArg Subtype.val (canonicalP_spec (n + 1) v)
  exact hw.trans (elementaryWord_value (n + 1) ij p)

theorem mark_coefficient :
    algebraEquiv.symm (ExecutableFreePolynomial.value (evaluate witness)) = witness.polynomial :=
  algebraEquiv.symm_apply_eq.mpr ((evaluate_exact witness).trans (polynomial_to_model witness).symm)

set_option maxHeartbeats 1000000 in
-- Reduce the marked polynomial evaluation through both free-algebra presentations.
theorem mark_eval (i : ℕ) :
    value (pValue (n + 1)) (markToken a i).val =
      transvectionUnit (top (n + 1) (markIndex n).val.1) (top (n + 1) (markIndex n).val.2)
        ((top (n + 1)).injective.ne (markIndex n).property) witness.polynomial :=
  (selected_token_eval a (markIndex n) (evaluate witness) (witness_available a) i).trans
    (congrArg (transvectionUnit (A := MatrixMachineWitness.A)
      (top (n + 1) (markIndex n).val.1) (top (n + 1) (markIndex n).val.2)
      ((top (n + 1)).injective.ne (markIndex n).property)) mark_coefficient)

theorem act_mark :
    act a l A s C (.inr (.inr ())) = C.action (ElementaryGermAction.root l P₀
      (killIndex (n + 1), constantCoeff l (f a) w witness.polynomial)) := by
  exact act_of_value a l A s C (.inr (.inr ())) (markIndex n) witness.polynomial (mark_eval a)

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedMarkAction
