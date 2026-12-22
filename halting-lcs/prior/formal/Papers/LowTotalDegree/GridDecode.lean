module

public import Papers.LowTotalDegree.GridGeometry
import Mathlib.Tactic

/-! Axis-conditioned decoding in the tensor-code appendix. These lemmas are
classical after conditioning on the outcome of Bob's table POVM, but they
allow arbitrary randomized answers of Alice conditional on that table. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {A Sym : Type*} [Fintype A] [Nonempty A] {m : ℕ}

theorem mismatch_triangle (a b c : Sym) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  classical
  by_cases hab : a = b
  · simp [hab]
  by_cases hbc : b = c
  · simp [hbc]
  rw [mismatch_of_ne hab, mismatch_of_ne hbc]
  linarith [mismatch_le_one a c]

/-- Distance to the nonempty base code on a single axis. -/
noncomputable def localCodeDistance (C : Finset (A → Sym)) (hC : C.Nonempty)
    (f : A → Sym) : ℝ :=
  C.inf' hC (distance f)

omit [Nonempty A] in
theorem localCodeDistance_le (C : Finset (A → Sym)) (hC : C.Nonempty)
    (f : A → Sym) (g : C) : localCodeDistance C hC f ≤ distance f g :=
  Finset.inf'_le _ g.property

/-- The mean local distance u_m(f), before robust tensor decoding. An
axis represented by a uniformly chosen grid point has uniform axis marginal. -/
noncomputable def axisCodeDistance (C : Finset (A → Sym)) (hC : C.Nonempty)
    (f : Point m A → Sym) : ℝ :=
  𝔼 i, 𝔼 x, localCodeDistance C hC (axisWord f i x)

/-- Alice's conditional distribution on answer words, for each axis. -/
noncomputable def axisEvaluationError (C : Finset (A → Sym)) (base : A)
    (p : Fin m → Point m A → C → ℝ) (f : Point m A → Sym) : ℝ :=
  𝔼 i, 𝔼 x, ∑ g, p i (axisKey base i x) g * mismatch (f x) (g.val (x i))

omit [Nonempty A] [Fintype A] in
private theorem update_axisKey {i : Fin m} (base a : A) (x : Point m A) :
    update (axisKey base i x) i a = update x i a := by
  simp [axisKey, update_idem]

/-- Because Alice's conditional distribution depends only on the axis, the
mean distance to the code is bounded by its mean evaluation error. -/
theorem axisCodeDistance_le_error (C : Finset (A → Sym)) (hC : C.Nonempty) (base : A)
    (p : Fin m → Point m A → C → ℝ) (hp : ∀ i x g, 0 ≤ p i x g)
    (hpsum : ∀ i x, ∑ g, p i x g = 1) (f : Point m A → Sym) :
    axisCodeDistance C hC f ≤ axisEvaluationError C base p f := by
  classical
  unfold axisCodeDistance axisEvaluationError
  refine expect_le_expect fun i _ => ?_
  have hLaw := expect_axis_position base i (fun q a =>
    ∑ g, p i q g * mismatch (f (update q i a)) (g.val a))
  simp only [update_axisKey, Function.update_eq_self] at hLaw
  rw [hLaw]
  refine expect_le_expect fun x _ => ?_
  simp only [expect_sum_comm, ← mul_expect]
  change localCodeDistance C hC (axisWord f i x) ≤
    ∑ g, p i (axisKey base i x) g * distance (axisWord f i x) g.val
  rw [← one_mul (localCodeDistance C hC (axisWord f i x)), ← hpsum i (axisKey base i x),
    Finset.sum_mul]
  exact sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (localCodeDistance_le C hC _ g) (hp i _ g)

omit [Nonempty A] in
/-- Changing a table to a decoded table raises evaluation error by at most
their relative Hamming distance. The loss of the original axis test controls
the resulting loss even when Alice randomizes separately on every axis. -/
theorem axis_decoded_error (hm : 0 < m) (C : Finset (A → Sym)) (base : A)
    (p : Fin m → Point m A → C → ℝ) (hp : ∀ i x g, 0 ≤ p i x g)
    (hpsum : ∀ i x, ∑ g, p i x g = 1) (f h : Point m A → Sym) :
    axisEvaluationError C base p h ≤ distance h f + axisEvaluationError C base p f := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold axisEvaluationError
  unfold distance
  conv_rhs =>
    rw [← Fintype.expect_const (ι := Fin m)
      ((𝔼 x : Point m A, mismatch (h x) (f x)))]
  simp only [← expect_add_distrib]
  refine expect_le_expect fun i _ => expect_le_expect fun x _ => ?_
  calc
    _ ≤ ∑ g, p i (axisKey base i x) g *
        (mismatch (h x) (f x) + mismatch (f x) (g.val (x i))) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (mismatch_triangle _ _ _) (hp i _ g)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]

/-- Combine robust decoding with the two axis-law lemmas: exactly the
`(1+R_m)` inflation in the proposition. -/
theorem axis_decoded_error_robust (hm : 0 < m) (C : Finset (A → Sym)) (hC : C.Nonempty)
    (base : A) (p : Fin m → Point m A → C → ℝ) (hp : ∀ i x g, 0 ≤ p i x g)
    (hpsum : ∀ i x, ∑ g, p i x g = 1) (f h : Point m A → Sym) {R : ℝ} (hR : 0 ≤ R)
    (hdecode : distance h f ≤ R * axisCodeDistance C hC f) :
    axisEvaluationError C base p h ≤ (1 + R) * axisEvaluationError C base p f := by
  have hu := mul_le_mul_of_nonneg_left (axisCodeDistance_le_error C hC base p hp hpsum f) hR
  have hv := axis_decoded_error hm C base p hp hpsum f h
  linarith

end Papers.LowTotalDegree.Grid
