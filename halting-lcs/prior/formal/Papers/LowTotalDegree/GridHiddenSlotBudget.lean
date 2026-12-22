module

public import Papers.LowTotalDegree.GridPairError
public import Papers.LowTotalDegree.GridSlotSupport
import Mathlib.Tactic

/-! The verifier chooses the tested slot independently of its ordered
question. The aggregate cost therefore uses the true mean of the two
squared errors, even when the strategy is not symmetric. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison RevisedTensor StrategyMatrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {T A N H : Type} [Fintype T] [Fintype A] [Fintype N] [Fintype H]

/-- The norm over the hidden fair choice pays for the aggregate of the
two slot RMS costs. -/
theorem grid_hidden_slot_meanHS (L R : T → A → Matrix H N ℂ) :
    meanHS L + meanHS R ≤
      2 * meanHS (fun (t : Bool × T) a => if t.1 then R t.2 a else L t.2 a) := by
  unfold meanHS
  have h :
      (𝔼 t : Bool × T, ∑ a, rectSquare (if t.1 then R t.2 a else L t.2 a)) =
        ((𝔼 t, ∑ a, rectSquare (L t a)) + (𝔼 t, ∑ a, rectSquare (R t a))) / 2 := by
    rw [Fintype.expect_prod_type, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    norm_num [add_comm]
  rw [h]
  have hnn (U : Matrix H N ℂ) : 0 ≤ rectSquare U :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self U).trace_nonneg).1
  exact grid_hidden_slot_rms
    (expect_nonneg fun t _ => sum_nonneg fun a _ => hnn _)
    (expect_nonneg fun t _ => sum_nonneg fun a _ => hnn _)

/-- Exact constants for the two insertions of the point POVM in the pair
branch. The resulting aggregate applies to the original ordered strategy. -/
theorem grid_hidden_pair_effect_budget [DecidableEq N] [DecidableEq H]
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : Bool → T → A → Matrix H H ℂ) (hE : ∀ b t, IsPOVM (E b t))
    (M P : Bool → T → A → Matrix N N ℂ)
    (hM : ∀ b t, IsPOVM (M b t)) (hP : ∀ b t, IsPOVM (P b t))
    (X : Matrix N N ℂ) {m δa δp : ℝ}
    (hm : 1 ≤ m) (ha : 0 ≤ δa) (hp : 0 ≤ δp)
    (hPair : (𝔼 t : Bool × T, rectLoss (V t.2 * X) (E t.1 t.2) (P t.1 t.2)) ≤ δp)
    (hAxis : (𝔼 t : Bool × T, rectLoss X (M t.1 t.2) (P t.1 t.2)) ≤ δa) :
    let ε := m * δa + δp
    let err b t a := localDilationError (V t) (E b t a) (M b t a) * X
    meanHS (err false) + meanHS (err true) ≤ 2 * (2 * √ε) := by
  dsimp only
  let err b t a := localDilationError (V t) (E b t a) (M b t a) * X
  have h := pair_effect_replacement_averaged (fun (t : Bool × T) => V t.2) (fun _ => hV _)
    (fun t => E t.1 t.2) (fun _ => hE _ _) (fun t => M t.1 t.2) (fun t => P t.1 t.2)
    (fun _ => hM _ _) (fun _ => hP _ _) X
  have hbudget : meanHS (fun (t : Bool × T) a => err t.1 t.2 a) ≤ 2 * √(m * δa + δp) := by
    refine (h.trans (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hPair (by norm_num)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAxis (by norm_num))))).trans ?_
    have hsum := grid_hidden_slot_rms (show 0 ≤ 2 * δp by positivity)
      (show 0 ≤ 2 * δa by positivity)
    rw [show (2 * δp + 2 * δa) / 2 = δp + δa by ring] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by nlinarith only [mul_le_mul_of_nonneg_right hm ha])) (by norm_num))
  have he (t : Bool × T) (a : A) :
      (if t.1 then err true t.2 a else err false t.2 a) = err t.1 t.2 a := by
    cases t.1 <;> rfl
  have hh := grid_hidden_slot_meanHS (err false) (err true)
  simp only [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num))

end Papers.LowTotalDegree.Grid
