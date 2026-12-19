module

public import Papers.LowTotalDegree.BCSHalting.BaseCanonicalSolutionOrdered
public import Papers.LowTotalDegree.BCSHalting.HaltingLinearReverse
public import Papers.LowTotalDegree.BCSHalting.HaltingPresentedCompleteness
public import Papers.LowTotalDegree.BCSHalting.BaseCertificateSearch
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineCodeOrder
import Mathlib.Tactic

/-! Mathematically complete forward and reverse passage from an ordinary
presentation to the explicitly compiled base game. The only remaining
input to soundness is the ordinary presentation's tracial obstruction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered

open BaseGame BaseSlofstraCompiler BaseSlofstraReverse BaseSolutionPresentationOrdered
open BaseGameGapOrdered
open HaltingLinearCompiler HaltingLinearReverse HaltingGroupWitness HaltingConjugacyWords
open QuantumParallelRepetition SlofstraSixRows BaseRowOrder
open BaseStrategyApproximationOrdered
open BaseRestrictionGap (U)
open BaseNormalClosureCertificate (Deductions Certificates markerComm markerFlip)

variable {I K : Type} [DecidableEq I] [DecidableEq K]
variable (R : K → Word I) (W : Word I)

abbrev involutory := markedRelators R W
abbrev IV := Var (Letter I) (K ⊕ Unit) (involutory R W)
abbrev IC := ConjIdx (involutory R W)
abbrev CV := FinalVar (IV R W) (IC R W)

abbrev compiled :=
  compile (rowLayout (involutory R W) (j I)) (conjugacy (involutory R W) (j I))

abbrev ordered :=
  compiledOrder (linearOrder (involutory R W) (j I)) (conjugacy (involutory R W) (j I))

abbrev onVar (i : IV R W) : FreeGroup (Gen (CV R W)) :=
  FreeGroup.of (.inl (.old (.old i)))

/-- Substitute the two involutory letters for each of the original generators. -/
def oldHom : FreeGroup I →* FreeGroup (Gen (CV R W)) :=
  FreeGroup.lift fun i => onVar R W (.x (.inl (i,false))) * onVar R W (.x (.inl (i,true)))

noncomputable abbrev sourceModel : Model (rowLayout (involutory R W) (j I))
    (SolutionGroup (ordered R W)) :=
  restrictCompiled (conjugacy (involutory R W) (j I)) (canonicalModel (ordered R W))

theorem source_conj (k : IC R W) :
    (conjugacy (involutory R W) (j I) k).Holds (sourceModel R W).val :=
  restrictCompiled_conjugacies (conjugacy (involutory R W) (j I))
    (canonicalModel (ordered R W)) k

/-- Interpret the user-facing signed-list convention as a true free-group word. -/
def asFree (w : Word I) : FreeGroup I := value FreeGroup.of w

omit [DecidableEq I] in
theorem value_map {G H : Type} [Group G] [Group H] (f : G →* H) (g : I → G) (w : Word I) :
    value (fun i => f (g i)) w = f (value g w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [ih]

theorem source_word (w : Word I) :
    eval (fun i => (sourceModel R W).val (.x i)) (expand w) =
      q (ordered R W) (oldHom R W (asFree w)) := by
  let A := sourceModel R W
  let f := (q (ordered R W)).comp (oldHom R W)
  have hSplit (i : I) :
      A.val (.x (.inl (i,false))) * A.val (.x (.inl (i,true))) = f (FreeGroup.of i) := by
    change _ = q (ordered R W) (oldHom R W (FreeGroup.of i))
    rw [oldHom, FreeGroup.lift_apply_of, map_mul]
    rfl
  rw [eval_expand _ _ (fun i => A.inv (.x i)) hSplit, value_map]
  rfl

theorem q_original_relator (k : K) :
    q (ordered R W) (oldHom R W (asFree (R k))) = 1 := by
  rw [← source_word]
  exact relator_eq_one (sourceModel R W) (source_conj R W) (.inl k)

private theorem eval_append' {V G : Type} [Group G] (f : V → G) (a b : List V) :
    eval f (a ++ b) = eval f a * eval f b := by
  simp [eval]

/-- The canonical quotient realizes the intended commutator and sign. -/
theorem q_marked_relator :
    q (ordered R W) (onVar R W (.x (j I))) =
      markerComm (q (ordered R W) (oldHom R W (asFree W)))
        (q (ordered R W) (onVar R W (.x (a I)))) := by
  let A := sourceModel R W
  let f := (q (ordered R W)).comp (oldHom R W)
  have h := relator_eq_one A (source_conj R W) (.inr ())
  change eval (fun i => A.val (.x i))
    (expand W ++ [a I] ++ expand (wordInverse W) ++ [a I, j I]) = 1 at h
  have hExpand (w : Word I) :
      eval (fun i => A.val (.x i)) (expand w) = value (fun i => f (FreeGroup.of i)) w := by
    apply eval_expand _ _ (fun i => A.inv (.x i))
    intro i
    change _ = q (ordered R W) (oldHom R W (FreeGroup.of i))
    rw [oldHom, FreeGroup.lift_apply_of, map_mul]
    rfl
  simp only [eval_append', hExpand, value_wordInverse, value_map, eval_cons,
    eval_nil, mul_one] at h
  have hInv (i : Letter I) : (A.val (.x i))⁻¹ = A.val (.x i) :=
    inv_eq_of_mul_eq_one_right (A.inv (.x i))
  change A.val (.x (j I)) = markerComm (f (asFree W)) (A.val (.x (a I)))
  unfold markerComm
  rw [hInv (a I)]
  apply mul_right_cancel (b := A.val (.x (j I)))
  rw [A.inv]
  simpa only [mul_assoc, asFree] using h.symm

theorem q_marker_flip :
    markerFlip (q (ordered R W) (onVar R W .t))
      (q (ordered R W) (onVar R W (.x (j I)))) =
      q (ordered R W) (J (CV R W)) * q (ordered R W) (onVar R W (.x (j I))) :=
  marker_flip (sourceModel R W) (source_conj R W)

/-- Exact deductions used when transferring normalized approximate models. -/
theorem compiledDeductions :
    Deductions (relator (compiled R W) (ordered R W))
      (fun k => oldHom R W (asFree (R k))) (oldHom R W (asFree W))
      (onVar R W (.x (a I))) (onVar R W (.x (j I))) (onVar R W .t) (J (CV R W)) := {
  old := fun k => in_normalClosure_of_q_eq_one _ (q_original_relator R W k)
  marker := in_normalClosure_of_q_eq_one _ (by
    simp only [markerComm, map_mul, map_inv]
    rw [q_marked_relator]
    exact mul_inv_cancel _)
  flip := in_normalClosure_of_q_eq_one _ (by
    simp only [markerFlip, map_mul, map_inv]
    change markerFlip (q (ordered R W) (onVar R W .t))
      (q (ordered R W) (onVar R W (.x (j I)))) * _ = 1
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
      (φ : FreeGroup I →* U n), (∀ k, hsDistance (φ (asFree (R k))) 1 ≤ (d : ℝ)) →
        hsDistance (φ (asFree W)) 1 < 1 / 2) :
    ∃ ξ : ℚ, 0 < ξ ∧ 0 < baseGap (compiled R W) ξ ∧
      entangledValue (game (compiled R W)) ≤ 1 - (baseGap (compiled R W) ξ : ℝ) := by
  apply base_gap_of_deductions (compiled R W) (ordered R W) _ _ _ _ _
    (compiledDeductions R W) d hd
  intro n _ _ _ φ hR
  exact hOldNo (φ.comp (oldHom R W)) hR

set_option maxSynthPendingDepth 24 in
instance compiledCheckEncodable [Encodable I] [Encodable K] :
    Encodable (checkIdx (compiled R W)) := by
  let D := compiled R W
  let _ : Encodable (IV R W) := inferInstanceAs (Encodable (Var _ _ _))
  let _ : Encodable (IC R W) := inferInstanceAs
    (Encodable (Letter I ⊕ ((Letter I × Bool) ⊕
      ((Σ r, Bool × Fin ((involutory R W) r).length) ⊕ Unit))))
  let _ : Encodable (CV R W) := inferInstanceAs (Encodable (SixVar _ _))
  let P (p : FinalRow (Row (Letter I)) (IV R W) (IC R W) × CV R W × CV R W) :=
    p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2
  let _ : DecidablePred P := fun p => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let _ : Encodable (IncPair D) := inferInstanceAs (Encodable {p // P p})
  dsimp only [checkIdx, Check]
  infer_instance

set_option maxSynthPendingDepth 24 in
/-- The exact deduction words found by terminating exhaustive search. -/
def compiledCertificates [Encodable I] [Encodable K] :
    Certificates (relator (compiled R W) (ordered R W))
      (fun k => oldHom R W (asFree (R k))) (oldHom R W (asFree W))
      (onVar R W (.x (a I))) (onVar R W (.x (j I))) (onVar R W .t) (J (CV R W)) :=
  (compiledDeductions R W).searchCertificates

set_option maxSynthPendingDepth 24 in
/-- The rational gap computed from the actual finite presentation. -/
def computedGap [Fintype I] [Fintype K] [Encodable I] [Encodable K] (d : ℚ) : ℚ :=
  baseGap (compiled R W) (certifiedTolerance _ (ordered R W) (compiledCertificates R W) d)

set_option maxSynthPendingDepth 24 in
theorem computedGap_pos [Fintype I] [Fintype K] [Encodable I] [Encodable K]
    {d : ℚ} (hd : 0 < d) : 0 < computedGap R W d :=
  baseGap_pos _ (certifiedTolerance_pos _ _ _ hd)

set_option maxSynthPendingDepth 24 in
theorem computedGap_le_one [Fintype I] [Fintype K] [Encodable I] [Encodable K]
    {d : ℚ} (hd : 0 < d) : (computedGap R W d : ℝ) ≤ 1 :=
  baseGap_le_one _ (certifiedTolerance_pos _ _ _ hd).le (certifiedTolerance_le _ _ _ hd.le)

set_option maxSynthPendingDepth 24 in
set_option maxHeartbeats 2000000 in
-- Resolve the nested finite instances for both Slofstra compiler stages.
/-- The actual executable rational gap bounds the entangled value on the
upstream presentation's no case. -/
theorem value_le_one_sub_computedGap [Fintype I] [Fintype K] [Encodable I] [Encodable K]
    (d : ℚ) (hd : 0 < d)
    (hOldNo : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
      (φ : FreeGroup I →* U n), (∀ k, hsDistance (φ (asFree (R k))) 1 ≤ (d : ℝ)) →
        hsDistance (φ (asFree W)) 1 < 1 / 2) :
    entangledValue (game (compiled R W)) ≤ 1 - (computedGap R W d : ℝ) := by
  unfold computedGap
  apply base_gap_of_certificates (compiled R W) (ordered R W) (compiledCertificates R W) d hd
  intro n _ _ _ φ hR
  exact hOldNo (φ.comp (oldHom R W)) hR

end Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered
