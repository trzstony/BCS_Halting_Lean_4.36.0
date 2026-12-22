module

public import Papers.LowTotalDegree.BCSHalting.PrecisionActualComponentSigns
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
import Mathlib.Tactic

/-! Identify the selected covariance tokens with the actual constant
elementary roots of the same selected action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedTokenActions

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

theorem letter_eval (t : PLetter (n + 1)) (i : ℕ) :
    value (pValue (n + 1)) (letterToken a t i).val = pValue (n + 1) t := by
  change value (pValue (n + 1)) (canonicalP (n + 1) [(t, false)]) = _
  rw [show value (pValue (n + 1)) (canonicalP (n + 1) [(t, false)]) =
    value (pValue (n + 1)) [(t, false)] from congrArg Subtype.val (canonicalP_spec _ _)]
  simp only [value_cons, value_nil, Bool.false_eq_true, ite_false, mul_one]

set_option maxHeartbeats 1800000 in
-- Compare the selected read with the literal binary transvection in the germ.
theorem act_binary (ij : RootIndex n) (j : HSign n) :
    act a l A s C (.inl (ij, j)) = φg (root ij.val.1 ij.val.2 ij.property 1) := by
  have ha := act_of_value a l A s C (.inl (ij, j)) ij (1 : MatrixMachineWitness.A)
    (fun i => letter_eval a (ij, 0) i)
  have h1 : constantCoeff l (f a) w (1 : MatrixMachineWitness.A) = (1 : P₀) := map_one _
  rw [h1] at ha
  change _ = manuscriptAction l d P₀ C.action (root ij.val.1 ij.val.2 ij.property 1)
  exact ha.trans (manuscriptAction_root l d P₀ C.action ij.property 1).symm

theorem act_column (t : POneLetter (n + 1)) :
    act a l A s C (.inr (.inl t)) = φg (ψg (columnGenerator n t).val) := by
  have ha := act_of_value a l A s C (.inr (.inl t)) t.val.1
    (coeff (FreeAlgebra.ι (ZMod 2)) t.val.2) (fun i => letter_eval a t.val i)
  have h₁ := congrArg C.action (includeConstant_columnGenerator l (tiles a) n t)
  exact ha.trans h₁.symm


end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedTokenActions
