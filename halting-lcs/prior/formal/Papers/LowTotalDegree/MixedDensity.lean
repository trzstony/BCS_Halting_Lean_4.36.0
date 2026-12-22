module

public import Papers.LowTotalDegree.StrategyMatrix
public import Papers.LowTotalDegree.Spectral
import Mathlib.Tactic

/-! A finite-dimensional density operator as the sum of Born models of square-root columns. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedDensity

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Kronecker

variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "D" => Matrix (ι × κ) (ι × κ) ℂ

/-- Rectangular coefficient matrix obtained by reshaping a column of the positive square root. -/
noncomputable def column {ρ : D} (hρ : ρ.PosSemidef) (e : ι × κ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => Joint.Spec.sqrtM hρ.isHermitian (i, j) e

lemma column_gram {ρ : D} (hρ : ρ.PosSemidef) :
    (∑ e, vecMulVec (Dilation.hs (column hρ e)).ofLp (star (Dilation.hs (column hρ e)).ofLp)) =
      ρ := by
  let R := Joint.Spec.sqrtM hρ.isHermitian
  have hR : Rᴴ = R := (Joint.Spec.sqrtM_herm hρ.isHermitian).eq
  have hRR : R * Rᴴ = ρ := by rw [hR, Joint.Spec.sqrtM_mul_self _ hρ]
  conv_rhs => rw [← hRR]
  ext p q
  simp only [column, Dilation.hs, WithLp.ofLp_toLp, Matrix.of_apply, Matrix.sum_apply,
    vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply]
  rfl

/-- The total vector quadratic form is exactly the density matrix's trace pairing. -/
lemma column_pairing {ρ : D} (hρ : ρ.PosSemidef) (X : D) :
    (∑ e, star (Dilation.hs (column hρ e)).ofLp ⬝ᵥ
      (X *ᵥ (Dilation.hs (column hρ e)).ofLp)) = (X * ρ).trace := by
  conv_rhs => rw [← column_gram hρ]
  exact (Joint.trace_mul_gram X (fun e => (Dilation.hs (column hρ e)).ofLp)).symm

/-- The sum of the unnormalized coefficient weights is the trace of the density operator. -/
theorem column_trace {ρ : D} (hρ : ρ.PosSemidef) :
    ∑ e, ((column hρ e)ᴴ * column hρ e).trace = ρ.trace := by
  simpa only [StrategyMatrix.trace_conjTranspose_mul_eq_dot, Matrix.one_mulVec, Matrix.one_mul]
    using column_pairing hρ (1 : D)

variable [Fintype A] [Fintype B]

open scoped Classical in
/-- All outcomes, and hence all bad-event probabilities, are retained by the column ensemble. -/
theorem column_event {ρ : D} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) :
    ∑ e, EndToEnd.pr (Dilation.hs (column hρ e)) M N bad =
      ∑ a, ∑ b, if bad a b then ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re else 0 := by
  classical
  unfold EndToEnd.pr
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : bad a b
  · simp only [h, ite_true, POVM.prob, POVM.kronecker, ← Complex.re_sum]
    rw [column_pairing]
  · simp only [h, ite_false, sum_const_zero]

open scoped Classical in
/-- A normalized density matrix supplies the unit-weight additive model for every test event. -/
theorem exists_additive_model {ρ : D} (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) :
    ∃ Z : (ι × κ) → Matrix ι κ ℂ, (∑ e, ((Z e)ᴴ * Z e).trace = 1) ∧
      ∀ (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop),
        ∑ e, EndToEnd.pr (Dilation.hs (Z e)) M N bad =
          ∑ a, ∑ b, if bad a b then ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re else 0 := by
  exact ⟨column hρ, (column_trace hρ).trans h₁, column_event hρ⟩

end Papers.LowTotalDegree.MixedDensity
