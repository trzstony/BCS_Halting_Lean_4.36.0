module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! The positive machine-to-base-game route. A halting tableau gives the
finite algebra and marked matrix-group witnesses. The actual signed linear
compiler then produces an exact finite-dimensional operator solution. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineBase

open Turing MatrixMachineWitness HaltingGroupWitness
open BaseGame BaseSlofstraCompiler HaltingLinearCompiler QuantumParallelRepetition

variable {Γ Λ K : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- The positive endpoint works for every list of additional identities that
are true on the fixed free-algebra matrix generators. -/
def signedRelators (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) :
    (K ⊕ Fin 4) ⊕ Unit → List (HaltingGroupWitness.Letter (MatrixMachineWitness.Letter n)) :=
  markedRelators (machineRelators n checks M input) (markedWord n)

abbrev Row (n : ℕ) (r : (K ⊕ Fin 4) ⊕ Unit →
    List (HaltingGroupWitness.Letter (MatrixMachineWitness.Letter n))) :=
  FinalRow (HaltingLinearCompiler.Row (HaltingGroupWitness.Letter (MatrixMachineWitness.Letter n)))
    (Var _ _ r) (ConjIdx r)

abbrev Variable (n : ℕ) (r : (K ⊕ Fin 4) ⊕ Unit →
    List (HaltingGroupWitness.Letter (MatrixMachineWitness.Letter n))) :=
  FinalVar (Var _ _ r) (ConjIdx r)

set_option maxSynthPendingDepth 24 in
def layout [DecidableEq K] (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) :
    Layout (Row n (signedRelators n checks M input))
      (Variable n (signedRelators n checks M input)) :=
  let r := signedRelators n checks M input
  let mark := j (MatrixMachineWitness.Letter n)
  let _ : DecidableEq (ConjIdx r) :=
    markedConjDecidableEq (machineRelators n checks M input) (markedWord n)
  compile (rowLayout r mark) (conjugacy r mark)

set_option maxSynthPendingDepth 24 in
set_option maxHeartbeats 700000 in
-- Nested permutation matrix and reindexing instances increase elaboration cost.
theorem finite_group_operatorSolution {I L Q : Type} [Group Q] [Finite Q]
    [DecidableEq I] [DecidableEq L] (rels : L → Word I) (W : Word I) (u : I → Q)
    (hRel : ∀ i, value u (rels i) = 1) (hMark : value u W ≠ 1) :
    let r := markedRelators rels W
    let mark := j I
    let _ : DecidableEq (ConjIdx r) := markedConjDecidableEq rels W
    ∃ m : ℕ, 0 < m ∧ Nonempty (OperatorSolution (compile (rowLayout r mark)
      (conjugacy r mark)) m) := by
  let r := markedRelators rels W
  let mark := j I
  let _ : DecidableEq (ConjIdx r) := markedConjDecidableEq rels W
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let P := Equiv.Perm (Bool × Q)
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (Bool × Q)))
  let E := WitnessGroup P
  let _ : Fintype E := inferInstanceAs (Fintype (Equiv.Perm (P × P)))
  obtain ⟨w, hInv, hW, hJ⟩ := finiteWitness_of_group rels W u hRel hMark
  obtain ⟨S, hS⟩ := finiteWitness_linearSolution (Q := P) r w hInv hW mark hJ
  let d := Fintype.card E
  let f := Matrix.reindexRingEquiv ℂ (Fintype.equivFin E)
  let S' := S.map f.toRingHom (fun _ => rfl)
  have hS' (i : ConjIdx r) : (conjugacy r mark i).Holds S'.val := by
    unfold Conjugacy.Holds at *
    change f (S.val _) * f (S.val _) * f (S.val _) = f (S.val _)
    rw [← map_mul, ← map_mul, hS i]
  let U := (compiledSolution (conjugacy r mark) S' hS').map
    (flattenFour d).toRingHom (flattenFour_star d)
  have hd : 0 < d := Fintype.card_pos
  exact ⟨4 * d, by omega, ⟨U.asOperatorSolution⟩⟩

set_option maxSynthPendingDepth 24 in
theorem halts_has_operatorSolution [DecidableEq K]
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (OperatorSolution (layout n checks M input) m) := by
  obtain ⟨R, _, _, v, hRel, hMark, _⟩ := halts_finite_matrix_witness n checks M input hChecks hhalt
  let Q := (Matrix (Index n) (Index n) R)ˣ
  let _ : Finite Q := finite_matrix_units n R
  exact finite_group_operatorSolution (Q := Q) _ _ (letterValue n v) hRel hMark

set_option maxSynthPendingDepth 24 in
theorem halts_base_perfect [Fintype K] [DecidableEq K]
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    ∃ T : Strategy (game (layout n checks M input)), T.winProbability = 1 := by
  obtain ⟨m, hm, ⟨S⟩⟩ := halts_has_operatorSolution n checks M input hChecks hhalt
  exact S.exists_perfect hm

end Papers.LowTotalDegree.BCSHalting.MatrixMachineBase
