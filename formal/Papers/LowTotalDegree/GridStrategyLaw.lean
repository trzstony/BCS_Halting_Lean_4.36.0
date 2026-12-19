module

public import Papers.LowTotalDegree.GridAxisFinalization
public import Papers.LowTotalDegree.GridOriginalTables
public import Papers.LowTotalDegree.GridConcretePairBudget
import Mathlib.Tactic

/-! The exact operational probabilities of the grid experiments. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset StrategyMatrix RevisedTensor Comparison _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators MatrixOrder ComplexOrder

variable {F S N H G D : Type} [Fintype F] [Nonempty F] [Fintype S] [DecidableEq S]
  [Fintype N] [Fintype H] [Fintype G] [Fintype D] {m : ℕ}

/-- The one-point symbol POVM is the actual conditional average over directions. -/
noncomputable def gridAxisAverage (A : AxisSingle m F → S → Matrix N N ℂ)
    (q : Point m F) (a : S) : Matrix N N ℂ :=
  ∑ i : Fin m, ((m : ℝ)⁻¹ : ℂ) • A (i,q) a

omit [Nonempty F] [Fintype F] [DecidableEq S] [Fintype N] in
theorem gridAxisAverage_povm [Finite N] [DecidableEq N] (hm : 0 < m)
    (A : AxisSingle m F → S → Matrix N N ℂ) (hA : ∀ t, IsPOVM (A t)) (q : Point m F) :
    IsPOVM (gridAxisAverage A q) := by
  let := Fintype.ofFinite N
  constructor
  · exact fun _ => posSemidef_sum _ fun _ _ => (hA _).1 _ |>.smul (by positivity)
  · unfold gridAxisAverage
    rw [sum_comm]
    simp only [← Finset.smul_sum, fun i : Fin m => (hA (i,q)).2, sum_const, card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0), one_smul]

omit [DecidableEq S] [Nonempty F] in
theorem grid_axis_average_loss (hm : 0 < m) (A : AxisSingle m F → S → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (R : Point m F → S → Matrix H H ℂ) :
    (𝔼 q, rectLoss Z (gridAxisAverage A q) (R q)) =
      𝔼 t : AxisSingle m F, rectLoss Z (A t) (R t.2) := by
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  rw [Fintype.expect_prod_type, expect_comm]
  refine expect_congr rfl fun q _ => ?_
  simp only [rectLoss, expect_sub_distrib, Fintype.expect_const]
  congr 1
  rw [grid_uniform_expect_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [gridAxisAverage, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    Complex.re_sum, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Fintype.card_fin]

omit [Fintype F] [Nonempty F] [DecidableEq S] in
theorem grid_rectLoss_isometry [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (Z : Matrix N N ℂ) (E : S → Matrix H H ℂ) (R : S → Matrix N N ℂ) :
    rectLoss (V * Z) E R = rectLoss Z (fun a => Vᴴ * E a * V) R := by
  simpa only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using
    rectLoss_isometric Z V (1 : Matrix N N ℂ) hV (by simp) E R

omit [Nonempty F] [DecidableEq S] in
theorem grid_rectLoss_frames [DecidableEq D] (V : Matrix N D ℂ) (J : Matrix H D ℂ)
    (hV : Vᴴ * V = 1) (hJ : Jᴴ * J = 1) {X : Matrix D D ℂ}
    (A : S → Matrix N N ℂ) (B : S → Matrix H H ℂ) :
    rectLoss (V * X * Jᴴ) A B =
      rectLoss X (fun a => Vᴴ * A a * V) (fun a => Jᴴ * B a * J) := by
  exact rectLoss_isometric X V J hV hJ A B

omit [Fintype F] [Nonempty F] in
open scoped Classical in
theorem gridEvalCost_eq_pointLoss {Q : Type} [Fintype Q]
    (p : Q → ℝ) (M : Q → S → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (T : (Q → S) → Matrix H H ℂ) :
    gridEvalCost p M Z T = ∑ q, p q * rectLoss Z (M q) (grp id T q) := by
  unfold gridEvalCost rectLoss
  refine sum_congr rfl fun q _ => congrArg (p q * ·) (congrArg ((Zᴴ * Z).trace.re - ·) ?_)
  calc
    _ = ∑ f, (M q (f q) * Z * T f * Zᴴ).trace.re := by
      exact sum_congr rfl fun f _ => congrArg Complex.re (by
        rw [trace_mul_comm _ Zᴴ]
        simp only [Matrix.mul_assoc])
    _ = ∑ a, ∑ f ∈ univ.filter (fun f : Q → S => f q = a),
        (M q a * Z * T f * Zᴴ).trace.re := by
      simpa only [id_eq] using (sum_eval id q (fun a f => (M q a * Z * T f * Zᴴ).trace.re))
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum, id_eq]

end Papers.LowTotalDegree.Grid
