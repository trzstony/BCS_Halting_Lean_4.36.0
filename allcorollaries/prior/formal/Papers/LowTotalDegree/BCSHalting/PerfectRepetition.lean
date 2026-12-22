module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Exact tensor powers of an unrestricted mixed-state strategy. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PerfectRepetition

open Matrix Finset QuantumParallelRepetition
open scoped ComplexOrder MatrixOrder Kronecker

variable {I N : Type} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]

def tensor (M : I → Matrix N N ℂ) : Matrix (I → N) (I → N) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

omit [DecidableEq N] in
theorem tensor_mul (U V : I → Matrix N N ℂ) :
    tensor U * tensor V = tensor (fun i => U i * V i) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => U i (x i) z * V i z (y i))).symm

omit [DecidableEq I] [DecidableEq N] [Fintype N] in
theorem tensor_adjoint (U : I → Matrix N N ℂ) :
    (tensor U)ᴴ = tensor (fun i => (U i)ᴴ) := by
  ext x y
  simp only [tensor, Matrix.conjTranspose_apply, star_prod]

omit [DecidableEq N] in
theorem tensor_trace (U : I → Matrix N N ℂ) :
    (tensor U).trace = ∏ i, (U i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensor]
  exact (Fintype.prod_sum (fun i z => U i z z)).symm

omit [Fintype N] [DecidableEq I] in
theorem tensor_one : tensor (fun _ : I => (1 : Matrix N N ℂ)) = 1 := by
  ext x y
  simp only [tensor, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · have hn : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
    obtain ⟨i, hi⟩ := hn
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
theorem tensor_positive (U : I → Matrix N N ℂ) (h : ∀ i, (U i).PosSemidef) :
    (tensor U).PosSemidef := by
  classical
  choose K hK using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
  have ht : tensor U = (tensor K)ᴴ * tensor K := by
    rw [tensor_adjoint, tensor_mul]
    congr 1
    funext i
    exact hK i
  rw [ht]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {O : Type} [Fintype O]

def tensorPOVM (P : I → POVM O N) : POVM (I → O) (I → N) where
  effect a := tensor (fun i => (P i).effect (a i))
  positive a := tensor_positive _ (fun i => (P i).positive (a i))
  complete := by
    ext x y
    simp only [Matrix.sum_apply, tensor]
    rw [← Fintype.prod_sum (fun i a => (P i).effect a (x i) (y i))]
    have he (i : I) : (∑ a, (P i).effect a (x i) (y i)) = (1 : Matrix N N ℂ) (x i) (y i) := by
      simpa only [Matrix.sum_apply] using congrFun (congrFun (P i).complete (x i)) (y i)
    simp only [he]
    exact congrFun (congrFun (tensor_one (I := I) (N := N)) x) y

/-- Group all Alice factors together and all Bob factors together by an
exact permutation of basis coordinates. -/
def regroup {M : Type} : ((I → N) × (I → M)) ≃ (I → N × M) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

def repeatedStrategy (S : Strategy G) (k : ℕ) : Strategy (G.repeat k) where
  Alice := Fin k → S.Alice
  Bob := Fin k → S.Bob
  state :=
    { matrix := (tensor (fun _ : Fin k => S.state.matrix)).submatrix regroup regroup
      positive := (Matrix.posSemidef_submatrix_equiv regroup).mpr
        (tensor_positive _ (fun _ => S.state.positive))
      trace_one := by
        simp only [Matrix.trace, diag_apply, Matrix.submatrix_apply]
        rw [regroup.sum_comp (fun x => tensor (fun _ : Fin k => S.state.matrix) x x)]
        change (tensor (fun _ : Fin k => S.state.matrix)).trace = 1
        rw [tensor_trace]
        simp only [S.state.trace_one, prod_const_one] }
  aliceMeasurement xs := tensorPOVM (fun i => S.aliceMeasurement (xs i))
  bobMeasurement ys := tensorPOVM (fun i => S.bobMeasurement (ys i))

omit [DecidableEq N] in
theorem trace_mul_hermitian_real (U V : Matrix N N ℂ) (hU : U.IsHermitian)
    (hV : V.IsHermitian) : ((U * V).trace.re : ℂ) = (U * V).trace := by
  have h : star ((U * V).trace) = (U * V).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hU.eq, hV.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

theorem repeatedStrategy_outcome (S : Strategy G) (k : ℕ) (xs : Fin k → X)
    (ys : Fin k → Y) (as : Fin k → A) (bs : Fin k → B) :
    (repeatedStrategy S k).outcomeProbability xs ys as bs =
      ∏ i, S.outcomeProbability (xs i) (ys i) (as i) (bs i) := by
  let E (i : Fin k) := S.jointEffect (xs i) (ys i) (as i) (bs i)
  let R (i : Fin k) := S.state.matrix * E i
  let e : ((Fin k → S.Alice) × (Fin k → S.Bob)) ≃
      (Fin k → S.Alice × S.Bob) := regroup
  have he : (repeatedStrategy S k).jointEffect xs ys as bs = (tensor E).submatrix e e := by
    ext ⟨u,v⟩ ⟨w,z⟩
    change (∏ i, (S.aliceMeasurement (xs i)).effect (as i) (u i) (w i)) *
      (∏ i, (S.bobMeasurement (ys i)).effect (bs i) (v i) (z i)) = _
    rw [← Finset.prod_mul_distrib]
    rfl
  unfold Strategy.outcomeProbability
  rw [he]
  change (((tensor (fun _ : Fin k => S.state.matrix)).submatrix e e *
    (tensor E).submatrix e e).trace).re = _
  rw [Matrix.submatrix_mul_equiv, tensor_mul]
  have htr : ((tensor R).submatrix e e).trace = (tensor R).trace :=
    e.sum_comp (fun x => tensor R x x)
  change (((tensor R).submatrix e e).trace).re = _
  rw [htr, tensor_trace]
  have hr (i : Fin k) : ((R i).trace.re : ℂ) = (R i).trace :=
    trace_mul_hermitian_real _ _ S.state.positive.isHermitian
      (S.jointEffect_positive (xs i) (ys i) (as i) (bs i)).isHermitian
  rw [show (∏ i, (R i).trace) = ∏ i, ((R i).trace.re : ℂ) from
    Finset.prod_congr rfl (fun i _ => (hr i).symm), ← Complex.ofReal_prod, Complex.ofReal_re]

theorem repeatedStrategy_win (S : Strategy G) (k : ℕ) :
    (repeatedStrategy S k).winProbability = S.winProbability ^ k := by
  classical
  let p (x : X) (y : Y) (a : A) (b : B) : ℝ :=
    if G.predicate x y a b = true then S.outcomeProbability x y a b else 0
  have h (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → A) (bs : Fin k → B) :
      (if (G.repeat k).predicate xs ys as bs = true then
        (repeatedStrategy S k).outcomeProbability xs ys as bs else 0) =
        ∏ i, p (xs i) (ys i) (as i) (bs i) := by
    simp only [Game.repeat_predicate_eq_true, repeatedStrategy_outcome]
    by_cases ht : ∀ i, G.predicate (xs i) (ys i) (as i) (bs i) = true
    · rw [ite_eq_left ht]
      simp only [ht, ite_true, p]
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      rw [ite_eq_right ht]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p, hi])).symm
  unfold Strategy.winProbability
  simp only [h, Game.repeat_questionWeight]
  have hf {D : Type} [Fintype D] (f : Fin k → D → ℝ) :
      (∑ a : Fin k → D, ∏ i, f i (a i)) = ∏ i, ∑ a, f i a :=
    (Fintype.prod_sum f).symm
  have hi (xs : Fin k → X) (ys : Fin k → Y) :
      (∑ as : Fin k → A, ∑ bs : Fin k → B, ∏ i, p (xs i) (ys i) (as i) (bs i)) =
        ∏ i, ∑ a, ∑ b, p (xs i) (ys i) a b := by
    calc
      _ = ∑ as : Fin k → A, ∏ i, ∑ b, p (xs i) (ys i) (as i) b :=
        Finset.sum_congr rfl (fun as _ => hf (fun i b => p (xs i) (ys i) (as i) b))
      _ = _ := hf (fun i a => ∑ b, p (xs i) (ys i) a b)
  simp only [hi, ← Finset.prod_mul_distrib]
  calc
    _ = ∑ xs : Fin k → X, ∏ i, ∑ y, G.questionWeight (xs i) y *
        (∑ a, ∑ b, p (xs i) y a b) :=
      Finset.sum_congr rfl (fun xs _ => hf (fun i y => G.questionWeight (xs i) y *
        (∑ a, ∑ b, p (xs i) y a b)))
    _ = ∏ _i : Fin k, ∑ x, ∑ y, G.questionWeight x y * (∑ a, ∑ b, p x y a b) :=
      hf (fun _ x => ∑ y, G.questionWeight x y * (∑ a, ∑ b, p x y a b))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact attained completeness after repetition, including zero rounds. -/
theorem repeatedStrategy_perfect (S : Strategy G) (h : S.winProbability = 1) (k : ℕ) :
    (repeatedStrategy S k).winProbability = 1 := by
  simp only [repeatedStrategy_win, h, one_pow]

end Papers.LowTotalDegree.BCSHalting.PerfectRepetition
