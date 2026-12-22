import NativeGridFeasibility

/-! Rational arithmetic expressions with directly computable magnitude
and Lipschitz certificates on a unit cube. Supports the absolute
polynomial residuals used to test matrix equations and inequalities. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

inductive Expr (d : ℕ) where
  | const : ℚ → Expr d
  | var : Fin d → Expr d
  | add : Expr d → Expr d → Expr d
  | neg : Expr d → Expr d
  | mul : Expr d → Expr d → Expr d
  | abs : Expr d → Expr d
  | max : Expr d → Expr d → Expr d

namespace Expr

variable {d : ℕ}

noncomputable def real : Expr d → (Fin d → ℝ) → ℝ
  | .const a, _ => a
  | .var i, x => x i
  | .add a b, x => real a x + real b x
  | .neg a, x => -(real a x)
  | .mul a b, x => real a x * real b x
  | .abs a, x => |real a x|
  | .max a b, x => Max.max (real a x) (real b x)

def rat : Expr d → (Fin d → ℚ) → ℚ
  | .const a, _ => a
  | .var i, x => x i
  | .add a b, x => rat a x + rat b x
  | .neg a, x => -(rat a x)
  | .mul a b, x => rat a x * rat b x
  | .abs a, x => |rat a x|
  | .max a b, x => Max.max (rat a x) (rat b x)

def bound : Expr d → ℚ
  | .const a => |a|
  | .var _ => 1
  | .add a b => bound a + bound b
  | .neg a => bound a
  | .mul a b => bound a * bound b
  | .abs a => bound a
  | .max a b => bound a + bound b

def lip : Expr d → ℚ
  | .const _ => 0
  | .var _ => 1
  | .add a b => lip a + lip b
  | .neg a => lip a
  | .mul a b => bound a * lip b + bound b * lip a
  | .abs a => lip a
  | .max a b => lip a + lip b

theorem bound_nonneg (e : Expr d) : 0 ≤ e.bound := by
  induction e <;> simp only [bound] <;> positivity

theorem lip_nonneg (e : Expr d) : 0 ≤ e.lip := by
  induction e <;> simp only [lip] <;> try positivity
  case mul a b ha hb =>
    exact add_nonneg (mul_nonneg a.bound_nonneg hb) (mul_nonneg b.bound_nonneg ha)

theorem cast_rat (e : Expr d) (x : Fin d → ℚ) :
    (e.rat x : ℝ) = e.real (fun i => (x i : ℝ)) := by
  induction e <;> simp [real, rat, *]

theorem continuous_real (e : Expr d) : Continuous e.real := by
  induction e with
  | const c => exact continuous_const
  | var i => exact continuous_apply i
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | abs a ha => exact ha.abs
  | max a b ha hb => exact ha.max hb

theorem real_bound (e : Expr d) {x : Fin d → ℝ} (hx : x ∈ cube d) :
    |e.real x| ≤ (e.bound : ℝ) := by
  induction e with
  | const a => simp [real, bound]
  | var i =>
    have h := hx i (Set.mem_univ i)
    simpa [real, bound, abs_of_nonneg h.1] using h.2
  | add a b ha hb =>
    simpa only [real, bound, Rat.cast_add] using
      (abs_add_le (a.real x) (b.real x)).trans (add_le_add ha hb)
  | neg a ha => simpa [real, bound] using ha
  | mul a b ha hb =>
    simpa only [real, bound, Rat.cast_mul, abs_mul] using
      mul_le_mul ha hb (abs_nonneg _) (Rat.cast_nonneg.mpr a.bound_nonneg)
  | abs a ha => simpa [real, bound] using ha
  | max a b ha hb =>
    rw [real, bound, Rat.cast_add]
    have ha' : 0 ≤ (a.bound : ℝ) := Rat.cast_nonneg.mpr a.bound_nonneg
    have hb' : 0 ≤ (b.bound : ℝ) := Rat.cast_nonneg.mpr b.bound_nonneg
    rcases le_total (a.real x) (b.real x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

private theorem abs_max_sub_max_le (a b c d : ℝ) :
    |Max.max a b - Max.max c d| ≤ |a-c| + |b-d| := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  all_goals
    simp only [max_eq_left, max_eq_right, *]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (a-c), neg_abs_le (a-c),
      le_abs_self (b-d), neg_abs_le (b-d), abs_nonneg (a-c), abs_nonneg (b-d)]

theorem real_lip (e : Expr d) {x y : Fin d → ℝ}
    (hx : x ∈ cube d) (hy : y ∈ cube d) {ε : ℝ} (_he : 0 ≤ ε)
    (hxy : ∀ i, |x i-y i| ≤ ε) :
    |e.real x-e.real y| ≤ (e.lip : ℝ)*ε := by
  induction e with
  | const a => simp [real, lip]
  | var i => simpa [real, lip] using hxy i
  | add a b ha hb =>
    simp only [real, lip, Rat.cast_add, add_mul]
    rw [show a.real x + b.real x - (a.real y + b.real y) =
      (a.real x-a.real y)+(b.real x-b.real y) by ring]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | neg a ha =>
    simpa only [real, lip, show -a.real x - -a.real y = -(a.real x-a.real y) by ring,
      abs_neg] using ha
  | mul a b ha hb =>
    simp only [real, lip, Rat.cast_add, Rat.cast_mul, add_mul]
    rw [show a.real x*b.real x-a.real y*b.real y =
       a.real x*(b.real x-b.real y)+b.real y*(a.real x-a.real y) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul (a.real_bound hx) hb (abs_nonneg _)
      (Rat.cast_nonneg.mpr a.bound_nonneg)
    have h₂ := mul_le_mul (b.real_bound hy) ha (abs_nonneg _)
      (Rat.cast_nonneg.mpr b.bound_nonneg)
    simpa only [mul_assoc] using add_le_add h₁ h₂
  | abs a ha =>
    simp only [real, lip]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ha
  | max a b ha hb =>
    simp only [real, lip, Rat.cast_add, add_mul]
    exact (abs_max_sub_max_le _ _ _ _).trans (add_le_add ha hb)

theorem rational_feasibility_iff (e : Expr d)
    (hnonneg : ∀ x ∈ cube d, 0 ≤ e.real x) :
    (∃ x ∈ cube d, e.real x = 0) ↔
      ∀ n : ℕ, 0 < n → ∃ v : Fin d → Fin (n+1),
        e.rat (ratGrid v) ≤ e.lip / (n : ℚ) := by
  apply (feasibility_iff_all_grids _ e.lip e.lip_nonneg e.continuous_real hnonneg
    (fun x hx y hy ε he hxy => e.real_lip hx hy he hxy)).trans
  constructor <;> intro h n hn <;> obtain ⟨v,hv⟩ := h n hn <;> refine ⟨v, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_rat, Rat.cast_div, Rat.cast_natCast]
    simpa only [cast_ratGrid] using hv
  · have h' : (e.rat (ratGrid v) : ℝ) ≤ ((e.lip / (n : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hv
    rw [cast_rat, Rat.cast_div, Rat.cast_natCast] at h'
    simpa only [cast_ratGrid] using h'

/-- Concrete finite test for all rational grid vertices. This Bool is
computed using finite enumeration and rational comparison. -/
def gridPass (e : Expr d) (n : ℕ) : Bool :=
  decide (∃ v : Fin d → Fin (n+1),
        e.rat (ratGrid v) ≤ e.lip / (n : ℚ))

theorem infeasible_iff_failed_grid (e : Expr d)
    (hnonneg : ∀ x ∈ cube d, 0 ≤ e.real x) :
    (¬ ∃ x ∈ cube d, e.real x = 0) ↔
      ∃ n : ℕ, 0 < n ∧ e.gridPass n = false := by
  rw [rational_feasibility_iff e hnonneg]
  simp only [gridPass, decide_eq_false_iff_not]
  push Not
  rfl

end Expr
end HaltingLCS.NativeGridFeasibility
#print axioms HaltingLCS.NativeGridFeasibility.Expr.rational_feasibility_iff
