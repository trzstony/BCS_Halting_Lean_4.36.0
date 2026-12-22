module

public import Papers.LowTotalDegree.OracleCorollaryDistance
public import Papers.LowTotalDegree.RevisedTensor.Theorem11
import Mathlib.Tactic

/-! A uniform oracle query uses exactly the point law in the verified line
decoder. The two opposite-side comparisons combine to the constant 8K. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum RevisedTensor StrategyMatrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J A C X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype C] [Fintype X]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq X]

local notation "D" => Matrix (I × J) (I × J) ℂ

/-- A uniform pushforward of the independent verifier coins. -/
def UniformQuery (w : C → ℝ) (x : C → X) : Prop :=
  ∀ z, (∑ c ∈ univ.filter (fun c => x c = z), w c) = (Fintype.card X : ℝ)⁻¹

theorem uniform_query_average (w : C → ℝ) (x : C → X) (h : UniformQuery w x)
    (f : X → ℝ) : ∑ c, w c * f (x c) = ∑ z, f z / Fintype.card X := by
  classical
  rw [← Finset.sum_fiberwise univ x (fun c => w c * f (x c))]
  refine sum_congr rfl fun z _ => ?_
  have he : (∑ c ∈ univ.filter (fun c => x c = z), w c * f (x c)) =
      ∑ c ∈ univ.filter (fun c => x c = z), w c * f z := by
    refine sum_congr rfl fun c hc => ?_
    rw [(mem_filter.mp hc).2]
  rw [he, ← sum_mul, h z]
  exact (div_eq_inv_mul ..).symm

theorem mixed_prob_map_left {L R S : Type} [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq S] {ρ : D} (hρ : ρ.PosSemidef) (P : POVM L I) (Q : POVM R J)
    (f : L → S) (bad : S → R → Prop) :
    MixedBlock.prob ρ (mapOutcome f P) Q bad =
      MixedBlock.prob ρ P Q (fun l r => bad (f l) r) := by
  simp only [MixedBlock.prob, ← MixedDensity.column_event hρ]
  exact sum_congr rfl fun e _ => pr_mapOutcome_left _ f P Q bad

theorem mixed_prob_map_right {L R S : Type} [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq S] {ρ : D} (hρ : ρ.PosSemidef) (P : POVM L I) (Q : POVM R J)
    (f : R → S) (bad : L → S → Prop) :
    MixedBlock.prob ρ P (mapOutcome f Q) bad =
      MixedBlock.prob ρ P Q (fun l r => bad l (f r)) := by
  simp only [MixedBlock.prob, ← MixedDensity.column_event hρ]
  exact sum_congr rfl fun e _ => pr_mapOutcome_right _ f P Q bad

theorem mixed_prob_mono {L R : Type} [Fintype L] [Fintype R] {ρ : D} (hρ : ρ.PosSemidef)
    (P : POVM L I) (Q : POVM R J) (e e' : L → R → Prop)
    (h : ∀ l r, e l r → e' l r) : MixedBlock.prob ρ P Q e ≤ MixedBlock.prob ρ P Q e' := by
  classical
  unfold MixedBlock.prob
  refine sum_le_sum fun l _ => sum_le_sum fun r _ => ?_
  by_cases he : e l r
  · simp [he, h l r he]
  · by_cases he' : e' l r
    · simpa only [ite_eq_right he, ite_eq_left he', born] using
        born_nonneg hρ (P.posSemidef l).nonneg (Q.posSemidef r).nonneg
    · simp [he, he']

/-- Evaluation groups the fixed codeword outcomes, not the verifier coins. -/
def evaluated {J' : Type} [Fintype J'] [DecidableEq J'] (Q : POVM (X → A) J') (x : X) :
    POVM A J' := mapOutcome (fun q => q x) Q

theorem evaluated_word_disagreement_le {ρ : D} (hρ : ρ.PosSemidef)
    (P : POVM (X → A) I) (Q : POVM (X → A) J) (z : X) :
    MixedBlock.prob ρ (evaluated P z) (evaluated Q z) (fun a b => a ≠ b) ≤
      MixedBlock.prob ρ P Q (fun f g => f ≠ g) := by
  unfold evaluated
  rw [mixed_prob_map_left hρ, mixed_prob_map_right hρ]
  exact mixed_prob_mono hρ P Q _ _ fun f g he hh => he (hh ▸ rfl)

theorem evaluated_bob_disagreement {ρ : D} (hρ : ρ.PosSemidef)
    (P : POVM (X → A) I) (B : POVM A J) (z : X) :
    MixedBlock.prob ρ (evaluated P z) B (fun a b => a ≠ b) =
      MixedBlock.prob ρ P B (fun f a => f z ≠ a) :=
  mixed_prob_map_left hρ P B (fun f => f z) _

private theorem actionEnergy_sub_comm (ρ L R : D) :
    actionEnergy ρ (L - R) = actionEnergy ρ (R - L) := by
  have he : L - R = -(R - L) := by abel
  rw [he]
  simp only [actionEnergy, rectSquare, Matrix.neg_mul, Matrix.conjTranspose_neg,
    Matrix.mul_neg, neg_neg]

omit [Fintype X] [DecidableEq X] [DecidableEq A] in
/-- The manuscript's point-measurement triangle inequality after the two
soundness comparisons. Each comparison pays twice its disagreement. -/
theorem two_comparisons_bound {ρ : D} (hρ : ρ.PosSemidef)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (x : C → X)
    (P : X → POVM A I) (B Q : X → POVM A J) (ε : ℝ)
    (hPB : ∑ c, w c * MixedBlock.prob ρ (P (x c)) (B (x c)) (fun a b => a ≠ b) ≤ ε)
    (hPQ : ∑ c, w c * MixedBlock.prob ρ (P (x c)) (Q (x c)) (fun a b => a ≠ b) ≤ ε) :
    √(∑ c, w c * ∑ a, actionEnergy ρ ((1 : Matrix I I ℂ) ⊗ₖ
      (CFC.sqrt ((Q (x c)).effect a) - CFC.sqrt ((B (x c)).effect a)))) ≤ √(8 * ε) := by
  let S := CFC.sqrt ρ
  let L (c : C) (a : A) : D := CFC.sqrt ((P (x c)).effect a) ⊗ₖ (1 : Matrix J J ℂ)
  let M (c : C) (a : A) : D := (1 : Matrix I I ℂ) ⊗ₖ CFC.sqrt ((B (x c)).effect a)
  let N (c : C) (a : A) : D := (1 : Matrix I I ℂ) ⊗ₖ CFC.sqrt ((Q (x c)).effect a)
  let F (c : C) (a : A) := (N c a - L c a) * S
  let G (c : C) (a : A) := (L c a - M c a) * S
  have hFG (c : C) (a : A) : F c a + G c a =
      ((1 : Matrix I I ℂ) ⊗ₖ (CFC.sqrt ((Q (x c)).effect a) -
        CFC.sqrt ((B (x c)).effect a))) * S := by
    unfold F G
    rw [← Matrix.add_mul, sub_add_sub_cancel]
    dsimp only [N, M]
    congr 1
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, mul_sub]
  have htri := rectSquare_weighted_triangle w hw F G
  simp only [hFG] at htri
  have hF : ∑ c, w c * ∑ a, rectSquare (F c a) ≤ 2 * ε := by
    calc
      _ ≤ ∑ c, w c * (2 * MixedBlock.prob ρ (P (x c)) (Q (x c)) (fun a b => a ≠ b)) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hw c)
        change (∑ a, actionEnergy ρ (N c a - L c a)) ≤ _
        calc
          _ = ∑ a, actionEnergy ρ (L c a - N c a) := sum_congr rfl fun a _ =>
            actionEnergy_sub_comm ρ (N c a) (L c a)
          _ ≤ _ := opposite_sqrt_distance hρ (P (x c)) (Q (x c))
      _ ≤ _ := by simp_rw [mul_left_comm (w _) 2, ← mul_sum]; linarith
  have hG : ∑ c, w c * ∑ a, rectSquare (G c a) ≤ 2 * ε := by
    calc
      _ ≤ ∑ c, w c * (2 * MixedBlock.prob ρ (P (x c)) (B (x c)) (fun a b => a ≠ b)) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hw c)
        exact opposite_sqrt_distance hρ (P (x c)) (B (x c))
      _ ≤ _ := by simp_rw [mul_left_comm (w _) 2, ← mul_sum]; linarith
  apply htri.trans
  calc
    _ ≤ √(2 * ε) + √(2 * ε) := add_le_add (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG)
    _ = _ := by
      rw [show 8 * ε = 4 * (2 * ε) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      ring


end Papers.LowTotalDegree.OracleCorollary
