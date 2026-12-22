module

public import Papers.LowTotalDegree.BCSHalting.RecoveryIntegration
import Mathlib.Tactic

/-! The local-branch law is the affine-line expectation of the fixed-line
ordered punctured experiments; finish the recovery given their bounds. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBranchAssembly

open Finset Matrix Cslib.Quantum
open LocalVerifierSampler RecoveryMaskMarginals RecoveryScore RecoveryIntegration
open RecoveryLineAdapter ThreeVariableVerifierCore
open scoped BigOperators ComplexOrder MatrixOrder

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {k b : ℕ}

omit [Algebra (ZMod 2) F] in
/-- The precise factorization of one local draw into its uniform line,
uniform ordered pair of distinct punctured indices, and uniform slot. -/
theorem draw_factorization {n : ℕ} (f : Draw F n → ℝ) :
    (𝔼 a : Draw F n, f a) =
      ∑ l : Line F n, EndToEnd.lineLaw l.val *
        (𝔼 p : DistinctPair F, 𝔼 i : Fin 3, f (l, p, i)) := by
  simp only [Draw, RecoveryMaskMarginals.expect_product]
  rw [expect_eq_inv_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [EndToEnd.lineLaw, ite_eq_left l.property, one_div, Fintype.card_coe]

variable [CharP F 2]
variable (D : AffineGameReuse.Data X Y k)
  {G : QuantumParallelRepetition.Game (Equation (Variable (F := F) D))
    (Variable (F := F) D) SampledComparisonGame.Answer Bool}

/-- The fixed-line rejection of the actual x question, before averaging
the local test over its line. -/
noncomputable def leftLineLoss (S : QuantumParallelRepetition.Strategy G)
    (x : X) (l : Line F (D.width x + 1)) : ℝ :=
  𝔼 p : DistinctPair F, 𝔼 i : Fin 3,
    let e := LocalVerifierSampler.equation l p (leftAddress D x l.val)
    reject D S e (e.1 i)

/-- The fixed-line rejection of the actual y question. -/
noncomputable def rightLineLoss (S : QuantumParallelRepetition.Strategy G)
    (y : Y) (l : Line F k) : ℝ :=
  𝔼 p : DistinctPair F, 𝔼 i : Fin 3,
    let e := LocalVerifierSampler.equation l p (rightAddress D y l.val)
    reject D S e (e.1 i)

omit [Algebra (ZMod 2) F] in
theorem leftDelta_factor (S : QuantumParallelRepetition.Strategy G) (x : X) :
    leftDelta D S x = ∑ l : Line F (D.width x + 1), EndToEnd.lineLaw l.val * leftLineLoss D S x l :=
  draw_factorization _

omit [Algebra (ZMod 2) F] in
theorem rightDelta_factor (S : QuantumParallelRepetition.Strategy G) (y : Y) :
    rightDelta D S y = ∑ l : Line F k, EndToEnd.lineLaw l.val * rightLineLoss D S y l :=
  draw_factorization _

/-- Given the two applications of the punctured block theorem at each
fixed line, the manuscript's same-state recovery follows without any
assumed local average identity or synthetic score. -/
theorem recover_from_fixed_lines (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk))
    (hq : 6400 ≤ Fintype.card F)
    (hL : ∀ x l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR : ∀ y l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  apply recover_from_actual_punctured D hb hk S hq
  · intro x
    rw [leftDelta_factor]
    exact choose_line_decoders (Nat.zero_lt_succ _) _ _ _ (hL x)
  · intro y
    rw [rightDelta_factor]
    exact choose_line_decoders hk _ _ _ (hR y)

end Papers.LowTotalDegree.BCSHalting.RecoveryBranchAssembly
