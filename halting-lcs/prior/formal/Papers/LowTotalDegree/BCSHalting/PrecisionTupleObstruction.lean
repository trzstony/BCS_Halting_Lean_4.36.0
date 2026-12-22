module

public import Papers.LowTotalDegree.BCSHalting.PrecisionMachineChecks
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineConditionalVerifier
import Mathlib.Tactic

/-! Match the exact growing-list obstruction in Section 6 to the existing
ordinary machine-presentation no-case. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionTupleObstruction

open Turing MatrixMachineWitness MatrixMachineConditionalVerifier MatrixMachineGap MatrixMachineBase
open PrecisionMachineChecks PrecisionFiniteCompiler PrecisionCompiledConsequences
open HaltingGroupWitness (Word value value_cons value_nil)
open SlofstraSixRows HaltingCompiledGapOrdered BaseRestrictionGap
open BaseGame QuantumParallelRepetition

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def TuplePasses {m : Type} [Fintype m] [DecidableEq m] (n k : ℕ) (hk : 0 < k)
    (h : Bounds n) (M : TM0.Machine Γ Λ) (u : List Γ)
    (U₀ : Letter (n + 1) → U m) : Prop :=
  Passes hk (machineSetup n k M u) h U₀ ∧ ∀ i : Fin 4,
    hsDistance (value U₀ (killWord (n + 1) (TableauPeriodicAlgebra.equationsOf M u i))) 1 ≤
      ((machineOutput n k hk h M u).2 : ℝ)

private theorem map_word {I G Q : Type} [Group G] [Group Q]
    (φ : G →* Q) (a : I → G) (w : HaltingGroupWitness.Word I) :
    φ (value a w) = value (fun i => φ (a i)) w := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rcases z with ⟨i, b⟩
    cases b <;> simp [ih]

private theorem obstruction_iff_assignments {I J : Type} (r : J → Word I)
    (w : Word I) (d : ℚ) :
    (∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (φ : FreeGroup I →* U m),
      (∀ i, hsDistance (φ (asFree (r i))) 1 ≤ (d : ℝ)) →
      hsDistance (φ (asFree w)) 1 < 1 / 2) ↔
    (∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (f : I → U m),
      (∀ i, hsDistance (value f (r i)) 1 ≤ (d : ℝ)) →
      hsDistance (value f w) 1 < 1 / 2) := by
  constructor
  · intro hNo m fm dm nm f hf
    let φ : FreeGroup I →* U m := FreeGroup.lift f
    have he (v : Word I) : φ (asFree v) = value f v :=
      RationalSOSFreeGroupEvaluation.lift_asFree f v
    have ht (i : J) : hsDistance (φ (asFree (r i))) 1 ≤ (d : ℝ) := by
      rw [he]
      exact hf i
    rw [← he w]
    exact @hNo m fm dm nm φ ht
  · intro hNo m fm dm nm φ hf
    let f : I → U m := fun i => φ (FreeGroup.of i)
    have he (v : Word I) : φ (asFree v) = value f v := map_word φ _ v
    have ht (i : J) : hsDistance (value f (r i)) 1 ≤ (d : ℝ) := by
      rw [← he]
      exact hf i
    rw [he w]
    exact @hNo m fm dm nm f ht

private theorem tracialNo_iff_list (n : ℕ) (L : List (Word (Letter n))) (d : ℚ)
    (M : TM0.Machine Γ Λ) (u : List Γ) :
    TracialNo n (fun i : Fin L.length => L.get i) M u d ↔
      ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (U₀ : Letter n → U m),
        (∀ w ∈ L, hsDistance (value U₀ w) 1 ≤ (d : ℝ)) →
        (∀ i : Fin 4, hsDistance (value U₀
          (killWord n (TableauPeriodicAlgebra.equationsOf M u i))) 1 ≤ (d : ℝ)) →
        hsDistance (value U₀ (markedWord n)) 1 < 1 / 2 := by
  unfold TracialNo
  rw [obstruction_iff_assignments]
  constructor
  · intro hNo m fm dm nm U₀ hL hK
    apply @hNo m fm dm nm U₀
    intro i
    cases i with
    | inl i => exact hL _ (List.get_mem L i)
    | inr i => exact hK i
  · intro hTuple m fm dm nm U₀ hU
    apply @hTuple m fm dm nm U₀
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact hU (.inl i)
    · intro i
      exact hU (.inr i)

theorem tracialNo_iff_tuple (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) (u : List Γ) :
    TracialNo (n + 1) (checks n k hk h M u) M u (machineOutput n k hk h M u).2 ↔
      ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
        (U₀ : Letter (n + 1) → U m),
        TuplePasses n k hk h M u U₀ → hsDistance (value U₀ (markedWord (n + 1))) 1 < 1 / 2 := by
  let L := (machineOutput n k hk h M u).1
  let d := (machineOutput n k hk h M u).2
  rw [show checks n k hk h M u = (fun i : Fin L.length => L.get i) from rfl,
    tracialNo_iff_list _ L d M u]
  constructor
  · intro h' m _ _ _ U₀ hU
    exact h' (m := m) U₀ hU.1 hU.2
  · intro h' m _ _ _ U₀ hL hK
    exact h' (m := m) U₀ ⟨hL, hK⟩

set_option maxSynthPendingDepth 32 in
set_option maxHeartbeats 2300000 in
-- Elaborate the two dependent variable alphabets in the compiled base game.
theorem base_value_le (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) (u : List Γ)
    (hNo : ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
      (U₀ : Letter (n + 1) → U m),
      TuplePasses n k hk h M u U₀ → hsDistance (value U₀ (markedWord (n + 1))) 1 < 1 / 2) :
    entangledValue (game (layout (n + 1) (checks n k hk h M u) M u)) ≤
      1 - (machineGap (n + 1) (checks n k hk h M u) M u (machineOutput n k hk h M u).2 : ℝ) :=
  base_value_le_one_sub_machine_gap (n + 1) (checks n k hk h M u) M u
    _ (tolerance_pos n k hk h M u) ((tracialNo_iff_tuple n k hk h M u).mpr hNo)

end Papers.LowTotalDegree.BCSHalting.PrecisionTupleObstruction
