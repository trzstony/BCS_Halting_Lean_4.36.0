module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode

/-! Renaming variables and their occurrences in equations preserves the
game's actual strategies, win probabilities, and unrestricted value. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierCodeRenaming

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {I V V' : Type} [Fintype I] [Fintype V] [Fintype V']

def renameEquation (e : V ≃ V') : Equation V ≃ Equation V' where
  toFun u := (e ∘ u.1, u.2)
  invFun u := (e.symm ∘ u.1, u.2)
  left_inv u := Prod.ext (funext fun i => e.symm_apply_apply (u.1 i)) rfl
  right_inv u := Prod.ext (funext fun i => e.apply_symm_apply (u.1 i)) rfl

noncomputable def sampler (e : V ≃ V') (S : Sampler I V) : Sampler I V' where
  mass := S.mass
  nonneg := S.nonneg
  normalized := S.normalized
  row i := renameEquation e (S.row i)
  slot := S.slot
  distinct i := e.injective.comp (S.distinct i)

open Classical in
omit [Fintype V] [Fintype V'] in
theorem accept_rename (e : V ≃ V') (r : Equation V) (v : V) (a : Answer) (b : Bool) :
    accept (renameEquation e r) (e v) a b = accept r v a b := by
  unfold accept
  simp only [renameEquation, Equiv.coe_fn_mk, Function.comp_apply, e.injective.eq_iff]

variable {S : Sampler I V}
noncomputable def back (e : V ≃ V') (T : Strategy (game (sampler e S))) : Strategy (game S) :=
  reindex _ T (renameEquation e) e


noncomputable def forward (e : V ≃ V') (T : Strategy (game S)) :
    Strategy (game (sampler e S)) :=
  reindex _ T (renameEquation e).symm e.symm

theorem forward_win (e : V ≃ V') (T : Strategy (game S)) :
    (forward e T).winProbability = T.winProbability := by
  rw [score_eq, score_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold pairScore
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (if accept (renameEquation e (S.row i)) (e ((S.row i).1 (S.slot i))) a b
    then (forward e T).outcomeProbability (renameEquation e (S.row i))
      (e ((S.row i).1 (S.slot i))) a b else 0) = _
  rw [accept_rename]
  have he : (forward e T).outcomeProbability (renameEquation e (S.row i))
      (e ((S.row i).1 (S.slot i))) a b =
        T.outcomeProbability (S.row i) ((S.row i).1 (S.slot i)) a b := by
    simp only [forward, Strategy.outcomeProbability, Strategy.jointEffect, reindex,
      Function.comp_apply, Equiv.symm_apply_apply]; rfl
  rw [he]

theorem back_win (e : V ≃ V') (T : Strategy (game (sampler e S))) :
    (back e T).winProbability = T.winProbability := by
  rw [score_eq, score_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold pairScore
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (if accept (S.row i) ((S.row i).1 (S.slot i)) a b then _ else 0) =
    (if accept (renameEquation e (S.row i)) (e ((S.row i).1 (S.slot i))) a b then _ else 0)
  rw [accept_rename]
  rfl

theorem value_eq (e : V ≃ V') : entangledValue (game (sampler e S)) = entangledValue (game S) := by
  unfold entangledValue
  congr 1
  ext w
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨back e T, back_win e T⟩
  · rintro ⟨T, rfl⟩
    exact ⟨forward e T, forward_win e T⟩

end Papers.LowTotalDegree.BCSHalting.VerifierCodeRenaming
