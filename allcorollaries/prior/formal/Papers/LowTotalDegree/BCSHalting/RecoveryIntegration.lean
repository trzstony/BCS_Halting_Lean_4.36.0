module

public import Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter
public import Papers.LowTotalDegree.BCSHalting.RecoveryScore
public import Papers.LowTotalDegree.BCSHalting.SharpBlock
import Mathlib.Tactic

/-! Assemble the sharp punctured decoding, one-bit affine recovery,
and exact repeated-game projective strategy on the original density. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryIntegration

open Matrix Finset Cslib.Quantum ThreeVariableVerifierCore LocalVerifierSampler
open RecoveryAffineDecoder RecoveryScore RecoveryLineAdapter RecoveryLineConditioning
open SampledComparisonGame
open scoped BigOperators ComplexOrder MatrixOrder

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {k b : ℕ}

noncomputable def constant : ℝ :=
  2 * (12 * EndToEnd.blockConstant 100 + 9) * sharpBlockConstant 3

theorem constant_ge_one : 1 ≤ constant := by
  have hb : 0 ≤ EndToEnd.blockConstant 100 := by
    unfold EndToEnd.blockConstant EndToEnd.boostConstant Tensor.K1
    positivity [EndToEnd.accuracyRadius_pos (by norm_num : (1 : ℝ) ≤ 100)]
  have hs : 1 ≤ sharpBlockConstant 3 := by
    unfold sharpBlockConstant
    norm_num
  unfold constant
  nlinarith only [hb, hs, mul_nonneg hb (sub_nonneg.mpr hs)]

variable [CharP F 2]
variable (D : AffineGameReuse.Data X Y k)
  {G : QuantumParallelRepetition.Game (Equation (Variable (F := F) D))
    (Variable (F := F) D) Answer Bool}

noncomputable def leftLineBit (S : QuantumParallelRepetition.Strategy G)
    (x : X) (l : Line F (D.width x + 1)) (i : Index F) : POVM Bool S.Bob :=
  asLocalPOVM (S.bobMeasurement (leftAddress D x l.val (address l i)))

noncomputable def rightLineBit (S : QuantumParallelRepetition.Strategy G)
    (y : Y) (l : Line F k) (i : Index F) : POVM Bool S.Bob :=
  asLocalPOVM (S.bobMeasurement (rightAddress D y l.val (address l i)))

/-- The two remaining inputs are exactly the intercept/slope guarantees
from applying the punctured block theorem on the actual local questions. -/
theorem recover_from_actual_punctured (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk))
    (hq : 6400 ≤ Fintype.card F)
    (HL : ∀ x, ∃ A : Line F (D.width x + 1) → POVM (F × F) S.Alice,
      (∑ l : Line F (D.width x + 1), EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (leftLineBit D S x l)) ≤
          sharpBlockConstant 3 * leftDelta D S x)
    (HR : ∀ y, ∃ A : Line F k → POVM (F × F) S.Alice,
      (∑ l : Line F k, EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (rightLineBit D S y l)) ≤
          sharpBlockConstant 3 * rightDelta D S y) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  let N (v : Variable (F := F) D) := asLocalPOVM (S.bobMeasurement v)
  have hL (x : X) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (left D x (Fin.init p) (p (Fin.last _)) r))
        (constant * leftDelta D S x)) := by
    obtain ⟨A, hA⟩ := HL x
    apply wordLocal_from_punctured S.state.positive S.state.trace_one
      (Nat.zero_lt_succ _) hq A _ (leftLineBit D S x) _ hA
    intro l r z
    simp only [leftLineBit, address_pointIndex, leftAddress, Sum.elim_inl, N]
  have hR (y : Y) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (right D y p r)) (constant * rightDelta D S y)) := by
    obtain ⟨A, hA⟩ := HR y
    apply wordLocal_from_punctured S.state.positive S.state.trace_one
      hk hq A _ (rightLineBit D S y) _ hA
    intro l r z
    simp only [rightLineBit, address_pointIndex, rightAddress, Sum.elim_inl, N]
  exact mainTex_projective_recovery D hb hk S constant_ge_one
    (leftLocal_of_words S.state.positive D N (leftDelta D S) constant
      (fun x => Classical.choice (hL x)))
    (rightLocal_of_words S.state.positive D N (rightDelta D S) constant
      (fun y => Classical.choice (hR y)))

end Papers.LowTotalDegree.BCSHalting.RecoveryIntegration
