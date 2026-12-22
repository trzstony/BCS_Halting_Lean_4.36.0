module

public import Papers.LowTotalDegree.BCSHalting.SerializedProjectiveRecovery
public import Papers.LowTotalDegree.BCSHalting.FixedWireLink
public import Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows
import Mathlib.Tactic

/-! Return the recovered projective strategy to the literal parallel
repetition of the original linear-system game. Both answer maps are
deterministic and operate by grouping its existing projectors. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseRepeatedProjectiveRecovery

open QuantumParallelRepetition AffineGameReuse BaseGame BaseToRevisedVerifier
open RepeatedAffineData VerifierPerfectBits
open scoped BigOperators

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
variable (D : Layout X V) (n : ℕ)

local notation "A₀" => BaseAffineData.data D
local notation "R" => RepeatedAffineData.data (BaseAffineData.data D) n

set_option maxHeartbeats 1100000 in
-- Use the flattened affine equations and original supported base incidences.
theorem to_repeated_base (T : Strategy (asGame R (repeatedWidth D)))
    (hT : GameDilation.IsProjective T) :
    ∃ S : Strategy ((BaseGame.game D).repeat n),
      S.Alice = T.Alice ∧ S.Bob = T.Bob ∧ HEq S.state T.state ∧ GameDilation.IsProjective S ∧
      T.winProbability ≤ S.winProbability := by
  let aCode (xs : Fin n → X) (a : Fin (n * Fintype.card V) → ZMod 2) (i : Fin n) :=
    BaseAffineData.decode D (xs i)
      (unflatten A₀ xs (restrictBits (repeatedWidth D xs) a) i)
  let bCode (_ : Fin n → V) (b : Fin n → ZMod 2) (i : Fin n) := zbit (b i)
  let S : Strategy ((BaseGame.game D).repeat n) := OutcomeLegalize.pushBoth T aCode bCode
  refine ⟨S, rfl, rfl, HEq.rfl, ⟨?_, ?_⟩, ?_⟩
  · exact fun xs a => ProjectiveLegalRows.pushed_idempotent
      (T.aliceMeasurement xs) (hT.1 xs) (aCode xs) a
  · exact fun ys b => ProjectiveLegalRows.pushed_idempotent
      (T.bobMeasurement ys) (hT.2 ys) (bCode ys) b
  apply OutcomeLegalize.pushBoth_win_le T aCode bCode
  · exact (questionWeight_eq A₀ (baseWidth D) (repeatedWidth D)).symm
  intro xs ys a b hw hacc
  apply (Game.repeat_predicate_eq_true _ _ _ _ _ _).mpr
  intro i
  have he := (asGame_predicate R (repeatedWidth D) xs ys a b).mp hacc i
  have he' := he.trans (RepeatedAffineData.signed_eq A₀ xs ys
    (restrictBits (repeatedWidth D xs) a) i)
  rw [questionWeight_eq A₀ (baseWidth D) (repeatedWidth D)] at hw
  change 0 < ∏ j : Fin n, (BaseGame.game D).questionWeight (xs j) (ys j) at hw
  have hi : 0 < (BaseGame.game D).questionWeight (xs i) (ys i) := by
    by_contra! h
    exact hw.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
      (le_antisymm h ((BaseGame.game D).weight_nonneg _ _)))
  apply decide_eq_true
  exact ⟨incidence_of_weight_pos D hi, BaseAffineData.decode_legal D _ _,
    congrArg zbit he'.symm⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option synthInstance.maxSize 980 in
-- Keep the common repeated affine and ordinary question types definitionally equal.
theorem recover_serialized_repetition (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (hq : 6400 ≤ Fintype.card F)
    (W : Strategy (FixedWireLink.representedGame e T D C g hC hg)) :
    ∃ S : Strategy ((BaseGame.game D).repeat (copyCount V C g)),
      S.Alice = W.Alice ∧ S.Bob = W.Bob ∧ HEq S.state W.state ∧ GameDilation.IsProjective S ∧
      1 - S.winProbability ≤ 52000 * RecoveryIntegration.constant * (1 - W.winProbability) := by
  obtain ⟨U, hUA, hUB, hUρ, hUP, hUL⟩ := SerializedProjectiveRecovery.projective_recovery e T
    (FixedWireLink.repeated D C g) (repeatedWidth D) (copyCount_pos C g hC hg) hq W
  obtain ⟨S, hSA, hSB, hSρ, hSP, hSL⟩ := to_repeated_base D (copyCount V C g) U hUP
  exact ⟨S, hSA.trans hUA, hSB.trans hUB, hSρ.trans hUρ, hSP,
    (sub_le_sub_left hSL 1).trans hUL⟩

end Papers.LowTotalDegree.BCSHalting.BaseRepeatedProjectiveRecovery
