import NativeBoundedStrategyReindex
import NativeMatrixInclusion

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeBoundedStrategyPadding

open QuantumParallelRepetition NativeBoundedStrategyReindex NativeMatrixInclusion
open scoped Kronecker ComplexOrder

noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

def inlEmbed (P E : Type) : P ↪ P ⊕ E :=
  ⟨Sum.inl, Sum.inl_injective⟩

private theorem twoBlock_inl {C P E : Type} [Fintype C] [DecidableEq C]
    [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (S : POVM C P) (T : POVM C E) (c : C) (i j : P) :
    (twoBlockPOVM S T).effect c (Sum.inl i) (Sum.inl j) = S.effect c i j := by
  simp [twoBlockPOVM, reindexedPOVM, dependentBlockPOVM,
    Equiv.sumEquivSigmaBool, Matrix.blockDiagonal'_apply]

def padStrategy (T : Strategy G) (E F : Type) [Fintype E] [Fintype F]
    (a₀ : A) (b₀ : B) : Strategy G := by
  classical
  let e := Function.Embedding.prodMap (inlEmbed T.Alice E) (inlEmbed T.Bob F)
  exact { Alice := T.Alice ⊕ E, Bob := T.Bob ⊕ F
          state := ⟨push e T.state.matrix, push_pos e T.state.positive,
            (push_trace e _).trans T.state.trace_one⟩
          aliceMeasurement := fun x =>
            twoBlockPOVM (T.aliceMeasurement x) (deterministicOutcomePOVM (d := E) a₀)
          bobMeasurement := fun y =>
            twoBlockPOVM (T.bobMeasurement y) (deterministicOutcomePOVM (d := F) b₀) }

theorem padStrategy_outcome (T : Strategy G) (E F : Type) [Fintype E] [Fintype F]
    (a₀ : A) (b₀ : B) (x : X) (y : Y) (a : A) (b : B) :
    (padStrategy T E F a₀ b₀).outcomeProbability x y a b = T.outcomeProbability x y a b := by
  classical
  let e := Function.Embedding.prodMap (inlEmbed T.Alice E) (inlEmbed T.Bob F)
  let LA := (twoBlockPOVM (T.aliceMeasurement x)
    (deterministicOutcomePOVM (d := E) a₀)).effect a
  let RB := (twoBlockPOVM (T.bobMeasurement y)
    (deterministicOutcomePOVM (d := F) b₀)).effect b
  let K := LA ⊗ₖ RB
  change (Matrix.trace (push e T.state.matrix * K)).re =
    (Matrix.trace (T.state.matrix * T.jointEffect x y a b)).re
  rw [push_trace_mul]
  have h : K.submatrix e e = T.jointEffect x y a b := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change LA (.inl i) (.inl k) * RB (.inl j) (.inl l) =
      ((T.aliceMeasurement x).effect a i k) * ((T.bobMeasurement y).effect b j l)
    simp only [LA, RB, twoBlock_inl]
  rw [h]

theorem padStrategy_win (T : Strategy G) (E F : Type) [Fintype E] [Fintype F]
    (a₀ : A) (b₀ : B) : (padStrategy T E F a₀ b₀).winProbability = T.winProbability := by
  simp only [Strategy.winProbability, padStrategy_outcome]

def finPad (T : Strategy G) (D : ℕ) (hA : Fintype.card T.Alice ≤ D)
    (hB : Fintype.card T.Bob ≤ D) (a₀ : A) (b₀ : B) : Strategy G := by
  let S := padStrategy T (Fin (D - Fintype.card T.Alice)) (Fin (D - Fintype.card T.Bob)) a₀ b₀
  have ha : Fintype.card S.Alice = D := by
    change Fintype.card (T.Alice ⊕ Fin (D - Fintype.card T.Alice)) = D
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hA]
  have hb : Fintype.card S.Bob = D := by
    change Fintype.card (T.Bob ⊕ Fin (D - Fintype.card T.Bob)) = D
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hB]
  exact changeBasis S (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)

theorem finPad_win (T : Strategy G) (D : ℕ) (hA : Fintype.card T.Alice ≤ D)
    (hB : Fintype.card T.Bob ≤ D) (a₀ : A) (b₀ : B) :
    (finPad T D hA hB a₀ b₀).winProbability = T.winProbability := by
  unfold finPad
  rw [changeBasis_win, padStrategy_win]

end

end HaltingLCS.NativeBoundedStrategyPadding

#print axioms HaltingLCS.NativeBoundedStrategyPadding.finPad_win
