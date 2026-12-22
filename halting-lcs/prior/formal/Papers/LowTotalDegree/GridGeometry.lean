module

public import CslibFrontier.Foundations.Probability.InnerProductResampling
public import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic

/-! Grid, axes, and exact sampling laws for the tensor-code appendix of main.tex. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

abbrev Point (m : ℕ) (A : Type*) := Fin m → A

/-- The base-code word on the axis through a point, in the given direction. -/
def axisWord {m : ℕ} {A Sym : Type*} (f : Point m A → Sym) (i : Fin m)
    (x : Point m A) : A → Sym :=
  fun a => f (update x i a)

/-- Tensor-code membership by all axis restrictions, including zero dimensions. -/
def IsTensorWord {m : ℕ} {A Sym : Type*} (C : Set (A → Sym)) (f : Point m A → Sym) :
    Prop := ∀ i x, axisWord f i x ∈ C

noncomputable def mismatch {Sym : Type*} (a b : Sym) : ℝ := by
  classical
  exact if a = b then 0 else 1

@[simp] theorem mismatch_self {Sym : Type*} (a : Sym) : mismatch a a = 0 := by
  classical
  simp [mismatch]

theorem mismatch_of_ne {Sym : Type*} {a b : Sym} (h : a ≠ b) : mismatch a b = 1 := by
  classical
  simp [mismatch, h]

theorem mismatch_nonneg {Sym : Type*} (a b : Sym) : 0 ≤ mismatch a b := by
  classical
  by_cases h : a = b <;> simp_all [mismatch]

theorem mismatch_le_one {Sym : Type*} (a b : Sym) : mismatch a b ≤ 1 := by
  classical
  by_cases h : a = b <;> simp_all [mismatch]

/-- Relative Hamming distance (a uniform expectation). -/
noncomputable def distance {A Sym : Type*} [Fintype A] (f g : A → Sym) : ℝ :=
  𝔼 x, mismatch (f x) (g x)

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A representative of an axis, with its free coordinate replaced by a fixed value. -/
def axisKey {m : ℕ} (base : A) (i : Fin m) (x : Point m A) : Point m A :=
  update x i base

/-- Conditioning on an axis, the checked position is uniform. This identity applies
to any model of Alice's answer that depends only on the direction and the axis key. -/
theorem expect_axis_position {m : ℕ} (base : A) (i : Fin m)
    (F : Point m A → A → ℝ) :
    (𝔼 x : Point m A, F (axisKey base i x) (x i)) =
      𝔼 x : Point m A, 𝔼 a, F (axisKey base i x) a := by
  rw [← Fintype.expect_expect_update (fun x : Point m A => F (axisKey base i x) (x i)) i]
  simp [axisKey, update_idem]

/-- On the same axis, the original checked point and its coordinate-resampled
counterpart are independent uniform positions given the axis. -/
theorem expect_axis_positions {m : ℕ} (base : A) (i : Fin m)
    (F : Point m A → A → A → ℝ) :
    (𝔼 x : Point m A, 𝔼 b, F (axisKey base i x) (x i) b) =
      𝔼 x : Point m A, 𝔼 a, 𝔼 b, F (axisKey base i x) a b :=
  expect_axis_position base i (fun k a => 𝔼 b, F k a b)

/-- Selecting a slot of an ordered independent pair does not alter the joint law
of the selected point and the other point. No conditioning on distinctness is used. -/
theorem expect_pair_slot {P : Type*} [Fintype P] (F : P → P → ℝ) :
    (𝔼 s : Bool, 𝔼 x : P, 𝔼 y : P, if s then F y x else F x y) =
      𝔼 x : P, 𝔼 y : P, F x y := by
  let q := 𝔼 x : P, 𝔼 y : P, F x y
  have h (s : Bool) :
      (𝔼 x : P, 𝔼 y : P, if s then F y x else F x y) = q := by
    cases s
    · simp [q]
    · simp only [ite_true, q]
      exact expect_comm univ univ (fun y x => F x y)
  simp only [h, Fintype.expect_const, q]

variable {Sym : Type*}

omit [Nonempty A] in
/-- Minimum relative Hamming distance tensorizes, using only the base distance
and axis legality. In particular this is valid for nonlinear base codes. -/
theorem distance_tensor_ge {C : Set (A → Sym)} {α : ℝ} (hα : 0 ≤ 1 - α)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    {m : ℕ} {f g : Point m A → Sym} (hf : IsTensorWord C f) (hg : IsTensorWord C g)
    (hne : f ≠ g) : (1 - α) ^ m ≤ distance f g := by
  classical
  induction m with
  | zero =>
    have hpoint : ∀ x : Point 0 A, f x ≠ g x := by
      intro x hx
      apply hne
      funext y
      rw [Subsingleton.elim y x]
      exact hx
    simp [distance, mismatch_of_ne (hpoint _)]
  | succ m ih =>
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    let u := Fin.tail x
    let fa (a : A) : Point m A → Sym := fun w => f (Fin.cons a w)
    let ga (a : A) : Point m A → Sym := fun w => g (Fin.cons a w)
    have hhead (a : A) : update x 0 a = Fin.cons a u := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    have haxisf : (fun a => fa a u) ∈ C := by
      have h := hf 0 x
      change (fun a => f (update x 0 a)) ∈ C at h
      simpa only [hhead] using h
    have haxisg : (fun a => ga a u) ∈ C := by
      have h := hg 0 x
      change (fun a => g (update x 0 a)) ∈ C at h
      simpa only [hhead] using h
    have hlocal : (1 - α) ≤ distance (fun a => fa a u) (fun a => ga a u) :=
      hC _ haxisf _ haxisg fun h => hx (by simpa [fa, ga, u] using congrFun h (x 0))
    have htensor (a : A) : IsTensorWord C (fa a) ∧ IsTensorWord C (ga a) := by
      constructor
      · intro i w
        have h := hf i.succ (Fin.cons a w)
        change (fun b => f (update (Fin.cons a w) i.succ b)) ∈ C at h
        change (fun b => f (Fin.cons a (update w i b))) ∈ C
        simpa only [← Fin.cons_update] using h
      · intro i w
        have h := hg i.succ (Fin.cons a w)
        change (fun b => g (update (Fin.cons a w) i.succ b)) ∈ C at h
        change (fun b => g (Fin.cons a (update w i b))) ∈ C
        simpa only [← Fin.cons_update] using h
    have hslice (a : A) :
        (1 - α) ^ m * mismatch (fa a u) (ga a u) ≤ distance (fa a) (ga a) := by
      by_cases he : fa a u = ga a u
      · rw [he, mismatch_self, mul_zero]
        exact expect_nonneg fun p _ => mismatch_nonneg (fa a p) (ga a p)
      · rw [mismatch_of_ne he, mul_one]
        exact ih (htensor a).1 (htensor a).2 (fun h => he (congrFun h _))
    rw [pow_succ, distance, Fin.expect_univ_cons]
    apply (mul_le_mul_of_nonneg_left hlocal (pow_nonneg hα _)).trans
    rw [distance, mul_expect]
    exact expect_le_expect fun a _ => hslice a

/-- The numerical separation used in the rounding argument. -/
theorem separation_half {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (hsmall : 64 * (m : ℝ) * α ≤ 1) :
    (1 / 2 : ℝ) ≤ 1 - α ∧ (1 / 2 : ℝ) ≤ (1 - α) ^ m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_right hm1 hα
  have hb : 0 ≤ 1 - α := by linarith
  have hBern : 1 - (m : ℝ) * α ≤ (1 - α) ^ m := by
    simpa only [← sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -α) (by linarith) m)
  exact ⟨by linarith, by linarith⟩

end Papers.LowTotalDegree.Grid
