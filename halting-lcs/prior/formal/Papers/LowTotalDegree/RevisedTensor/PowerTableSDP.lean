module

public import Papers.LowTotalDegree.RevisedTensor.PowerPOVM
public import Papers.LowTotalDegree.RevisedTensor.TableSDP
import Mathlib.Tactic

/-! The separate-label score on a tensor power factors as an operator. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {Q A N H S I : Type*} [Fintype Q] [Fintype N] [Fintype H] [Fintype S]

def separateEval (n : ℕ) (g : PowerIndex (Q → A) n) (x : PowerIndex Q n) : PowerIndex A n :=
  powerMap₂ (fun f y => f y) n g x

def labelOperatorPower (D : I → Matrix H H ℂ) :
    (n : ℕ) → PowerIndex I n → Matrix (PowerIndex H n) (PowerIndex H n) ℂ
  | 0, _ => Matrix.of fun _ _ => 1
  | n+1, (i, is) => D i ⊗ₖ labelOperatorPower D n is

omit [Fintype H] in
theorem labelOperatorPower_table (l : CommonBlockLaw S Q) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (n : ℕ) (g : PowerIndex (Q → A) n) :
    tableOperator (lawPower l n).point (effectPower M n) (matrixPower Z n) (separateEval n g) =
      labelOperatorPower (tableOperator l.point M Z) n g := by
  induction n with
  | zero =>
    ext i j
    simp only [tableOperator, lawPower, Fintype.sum_unique, Complex.ofReal_one, one_smul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, matrixPower, effectPower,
      labelOperatorPower, star_one, one_mul]
  | succ n ih =>
    change _ = tableOperator l.point M Z g.1 ⊗ₖ labelOperatorPower (tableOperator l.point M Z) n g.2
    rw [← ih g.2]
    let D (x : Q) := (l.point x : ℂ) • (Zᴴ * M x (g.1 x) * Z)
    let D' (x : PowerIndex Q n) := ((lawPower l n).point x : ℂ) •
      ((matrixPower Z n)ᴴ * effectPower M n x (separateEval n g.2 x) * matrixPower Z n)
    calc
      _ = ∑ x : Q × PowerIndex Q n, D x.1 ⊗ₖ D' x.2 := by
        refine sum_congr rfl fun x _ => ?_
        change ((l.point x.1 * (lawPower l n).point x.2 : ℝ) : ℂ) •
          ((Z ⊗ₖ matrixPower Z n)ᴴ * (M x.1 (g.1 x.1) ⊗ₖ
            effectPower M n x.2 (separateEval n g.2 x.2)) * (Z ⊗ₖ matrixPower Z n)) = _
        simp only [D, D', Complex.ofReal_mul, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
        rw [mul_comm]
      _ = _ := sum_kronecker_prod D D'

omit [Fintype H] in
theorem labelOperatorPower_majorant (D : I → Matrix H H ℂ) (Y : Matrix H H ℂ)
    (hD : ∀ i, (D i).PosSemidef) (hY : Y.PosSemidef) (hle : ∀ i, (Y - D i).PosSemidef) (n : ℕ) :
    ∀ g, (labelOperatorPower D n g).PosSemidef ∧
      (matrixPower Y n).PosSemidef ∧ (matrixPower Y n - labelOperatorPower D n g).PosSemidef := by
  induction n with
  | zero =>
    classical
    intro g
    have h : matrixPower Y 0 = 1 := by
      ext i j
      rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
      rfl
    have h' : labelOperatorPower D 0 g = matrixPower Y 0 := rfl
    rw [h', h, sub_self]
    exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosSemidef.zero⟩
  | succ n ih =>
    intro g
    obtain ⟨hd, hy, hh⟩ := ih g.2
    exact ⟨(hD g.1).kronecker hd, hY.kronecker hy, tensor_majorizes _ _ _ _ hY hd (hle g.1) hh⟩

theorem matrixPower_square_trace (Y : Matrix H H ℂ) (n : ℕ) :
    (matrixPower Y n).trace = Y.trace ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, matrixPower, Matrix.trace, Matrix.diag_apply, Fintype.sum_unique,
      Matrix.of_apply]
  | succ n ih =>
    change (Y ⊗ₖ matrixPower Y n).trace = _
    rw [Matrix.trace_kronecker, ih, pow_succ']

omit [Fintype N] [Fintype Q] in
theorem collective_power_score_le [Fintype I] [Nonempty I] [DecidableEq H]
    (D : I → Matrix H H ℂ) (Y : Matrix H H ℂ) (hD : ∀ i, (D i).PosSemidef)
    (hY : Y.PosSemidef) (hle : ∀ i, (Y - D i).PosSemidef) (n : ℕ)
    (P : PowerIndex I n → Matrix (PowerIndex H n) (PowerIndex H n) ℂ)
    (hP : Comparison.IsPOVM P) :
    (∑ g, (P g * labelOperatorPower D n g).trace.re) ≤ Y.trace.re ^ n := by
  have hdom := labelOperatorPower_majorant D Y hD hY hle n
  have hy : (matrixPower Y n).PosSemidef := (hdom (Classical.choice inferInstance)).2.1
  have h := Cslib.Quantum.POVM.sum_trace_mul_le_trace_of_le P _ _
    hP.1 hP.2.le hy (fun g => Matrix.le_iff.mpr (hdom g).2.2)
  have hyim : Y.trace.im = 0 := (Complex.nonneg_iff.mp hY.trace_nonneg).2.symm
  have hyre : (Y.trace.re : ℂ) = Y.trace := Complex.ext (Complex.ofReal_re _) (hyim ▸ rfl)
  have ht : (matrixPower Y n).trace.re = Y.trace.re ^ n := by
    rw [matrixPower_square_trace, ← hyre, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_re]
  simpa only [Complex.re_sum, ht] using Complex.re_le_re h

omit [Fintype N] [Fintype Q] in
theorem collective_power_postprocess_le {O : Type*} [Fintype O]
    [Nonempty I] [DecidableEq H]
    (D : I → Matrix H H ℂ) (Y : Matrix H H ℂ) (hD : ∀ i, (D i).PosSemidef)
    (hY : Y.PosSemidef) (hle : ∀ i, (Y - D i).PosSemidef) (n : ℕ)
    (k : O → PowerIndex I n) (P : O → Matrix (PowerIndex H n) (PowerIndex H n) ℂ)
    (hP : Comparison.IsPOVM P) :
    (∑ g, (P g * labelOperatorPower D n (k g)).trace.re) ≤ Y.trace.re ^ n := by
  have hdom := labelOperatorPower_majorant D Y hD hY hle n
  have hy : (matrixPower Y n).PosSemidef := (hdom (Classical.choice inferInstance)).2.1
  have h := Cslib.Quantum.POVM.sum_trace_mul_le_trace_of_le P _ _
    hP.1 hP.2.le hy (fun g => Matrix.le_iff.mpr (hdom (k g)).2.2)
  have hyim : Y.trace.im = 0 := (Complex.nonneg_iff.mp hY.trace_nonneg).2.symm
  have hyre : (Y.trace.re : ℂ) = Y.trace := Complex.ext (Complex.ofReal_re _) (hyim ▸ rfl)
  have ht : (matrixPower Y n).trace.re = Y.trace.re ^ n := by
    rw [matrixPower_square_trace, ← hyre, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_re]
  simpa only [Complex.re_sum, ht] using Complex.re_le_re h

end Papers.LowTotalDegree.RevisedTensor
