module

public import Papers.LowTotalDegree.BCSHalting.BaseCanonicalSolution
public import Papers.LowTotalDegree.BCSHalting.HaltingLinearReverse
public import Papers.LowTotalDegree.BCSHalting.HaltingPresentedCompleteness
import Mathlib.Tactic

/-! Mathematically complete forward and reverse passage from an ordinary
presentation to the explicitly compiled base game. The only remaining
input to soundness is the ordinary presentation's tracial obstruction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingCompiledGap

open BaseGame BaseSlofstraCompiler BaseSlofstraReverse BaseSolutionPresentation BaseGameGap
open HaltingLinearCompiler HaltingLinearReverse HaltingGroupWitness HaltingConjugacyWords
open QuantumParallelRepetition SlofstraSixRows
open BaseRestrictionGap (U)
open BaseNormalClosureCertificate (Deductions markerComm markerFlip)

variable {I K : Type} [DecidableEq I] [DecidableEq K]
variable (R : K → FreeGroup I) (W : FreeGroup I)

abbrev involutory := markedRelators (fun k => ofFreeWord (R k)) (ofFreeWord W)
abbrev IV := Var (Letter I) (K ⊕ Unit) (involutory R W)
abbrev IC := ConjIdx (involutory R W)
abbrev CV := FinalVar (IV R W) (IC R W)

abbrev compiled :=
  compile (rowLayout (involutory R W) (j I)) (conjugacy (involutory R W) (j I))

abbrev onVar (i : IV R W) : FreeGroup (Gen (CV R W)) :=
  FreeGroup.of (.inl (.old (.old i)))

/-- Substitute the two involutory letters for each of the original generators. -/
def oldHom : FreeGroup I →* FreeGroup (Gen (CV R W)) :=
  FreeGroup.lift fun i => onVar R W (.x (.inl (i,false))) * onVar R W (.x (.inl (i,true)))

noncomputable abbrev sourceModel : Model (rowLayout (involutory R W) (j I))
    (SolutionGroup (compiled R W)) :=
  restrictCompiled (conjugacy (involutory R W) (j I)) (canonicalModel (compiled R W))

theorem source_conj (k : IC R W) :
    (conjugacy (involutory R W) (j I) k).Holds (sourceModel R W).val :=
  restrictCompiled_conjugacies (conjugacy (involutory R W) (j I))
    (canonicalModel (compiled R W)) k

theorem source_word (w : FreeGroup I) :
    eval (fun i => (sourceModel R W).val (.x i)) (expand (ofFreeWord w)) =
      q (compiled R W) (oldHom R W w) := by
  let A := sourceModel R W
  let f := (q (compiled R W)).comp (oldHom R W)
  have hSplit (i : I) :
      A.val (.x (.inl (i,false))) * A.val (.x (.inl (i,true))) = f (FreeGroup.of i) := by
    change _ = q (compiled R W) (oldHom R W (FreeGroup.of i))
    rw [oldHom, FreeGroup.lift_apply_of, map_mul]
    rfl
  rw [eval_expand _ _ (fun i => A.inv (.x i)) hSplit, value_ofFreeWord]
  exact (FreeGroup.lift_unique f (fun _ => rfl)).symm

theorem q_original_relator (k : K) : q (compiled R W) (oldHom R W (R k)) = 1 := by
  rw [← source_word]
  exact relator_eq_one (sourceModel R W) (source_conj R W) (.inl k)

private theorem eval_append' {V G : Type} [Group G] (f : V → G) (a b : List V) :
    eval f (a ++ b) = eval f a * eval f b := by
  simp [eval]

/-- The canonical quotient realizes the intended commutator and sign. -/
theorem q_marked_relator :
    q (compiled R W) (onVar R W (.x (j I))) =
      markerComm (q (compiled R W) (oldHom R W W))
        (q (compiled R W) (onVar R W (.x (a I)))) := by
  let A := sourceModel R W
  let f := (q (compiled R W)).comp (oldHom R W)
  have h := relator_eq_one A (source_conj R W) (.inr ())
  change eval (fun i => A.val (.x i))
    (expand (ofFreeWord W) ++ [a I] ++ expand (wordInverse (ofFreeWord W)) ++ [a I, j I]) = 1 at h
  have hExpand (w : Word I) :
      eval (fun i => A.val (.x i)) (expand w) = value (fun i => f (FreeGroup.of i)) w := by
    apply eval_expand _ _ (fun i => A.inv (.x i))
    intro i
    change _ = q (compiled R W) (oldHom R W (FreeGroup.of i))
    rw [oldHom, FreeGroup.lift_apply_of, map_mul]
    rfl
  simp only [eval_append', hExpand, value_wordInverse, value_ofFreeWord, eval_cons,
    eval_nil, mul_one] at h
  have hLift : FreeGroup.lift (fun i => f (FreeGroup.of i)) W = f W :=
    (FreeGroup.lift_unique f (fun _ => rfl)).symm
  rw [hLift] at h
  have hInv (i : Letter I) : (A.val (.x i))⁻¹ = A.val (.x i) :=
    inv_eq_of_mul_eq_one_right (A.inv (.x i))
  change A.val (.x (j I)) = markerComm (f W) (A.val (.x (a I)))
  unfold markerComm
  rw [hInv (a I)]
  apply mul_right_cancel (b := A.val (.x (j I)))
  rw [A.inv]
  simpa only [mul_assoc] using h.symm

theorem q_marker_flip :
    markerFlip (q (compiled R W) (onVar R W .t))
      (q (compiled R W) (onVar R W (.x (j I)))) =
      q (compiled R W) (J (CV R W)) * q (compiled R W) (onVar R W (.x (j I))) :=
  marker_flip (sourceModel R W) (source_conj R W)

/-- Exact deductions used when transferring normalized approximate models. -/
theorem compiledDeductions :
    Deductions (relator (compiled R W)) (fun k => oldHom R W (R k)) (oldHom R W W)
      (onVar R W (.x (a I))) (onVar R W (.x (j I))) (onVar R W .t) (J (CV R W)) := {
  old := fun k => in_normalClosure_of_q_eq_one _ (q_original_relator R W k)
  marker := in_normalClosure_of_q_eq_one _ (by
    simp only [markerComm, map_mul, map_inv]
    rw [q_marked_relator]
    exact mul_inv_cancel _)
  flip := in_normalClosure_of_q_eq_one _ (by
    simp only [markerFlip, map_mul, map_inv]
    change markerFlip (q _ (onVar R W .t)) (q _ (onVar R W (.x (j I)))) * _ = 1
    rw [q_marker_flip]
    exact mul_inv_cancel _) }

set_option maxSynthPendingDepth 24 in
set_option maxHeartbeats 2000000 in
-- Resolve the nested finite instances for both Slofstra compiler stages.
/-- From a single original presentation's no-case promise, the same
explicit binary-system game as in attained completeness has positive rational
gap for every finite-dimensional mixed strategy. -/
theorem value_gap [Fintype I] [Fintype K] (d : ℚ) (hd : 0 < d)
    (hOldNo : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
      (φ : FreeGroup I →* U n), (∀ k, hsDistance (φ (R k)) 1 ≤ (d : ℝ)) →
        hsDistance (φ W) 1 < 1 / 2) :
    ∃ ξ : ℚ, 0 < ξ ∧ 0 < baseGap (compiled R W) ξ ∧
      entangledValue (game (compiled R W)) ≤ 1 - (baseGap (compiled R W) ξ : ℝ) := by
  apply base_gap_of_deductions (compiled R W) _ _ _ _ _ (compiledDeductions R W) d hd
  intro n _ _ _ φ hR
  exact hOldNo (φ.comp (oldHom R W)) hR

end Papers.LowTotalDegree.BCSHalting.HaltingCompiledGap
