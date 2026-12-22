module

public import Papers.LowTotalDegree.RevisedTensor.ModulusKrausLift
import Mathlib.Tactic

/-! Marginals and mass of the regularized product list in (M11). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

/-- The unweighted product list before any state-preserving checks. -/
def challengerPair (W : I → Matrix N N ℂ) (R : Matrix N N ℂ) (i j : I) :=
  W i * R * W j

omit [Fintype I] in
theorem challengerPair_reflect (W : I → Matrix N N ℂ) {R : Matrix N N ℂ}
    (hR : R.IsHermitian) (hW : ∀ i, (W i).IsHermitian) (i j : I) :
    (challengerPair W R i j)ᴴ = challengerPair W R j i := by
  simp only [challengerPair, Matrix.conjTranspose_mul, hR.eq, (hW _).eq, Matrix.mul_assoc]

theorem challengerPair_left_exact (W : I → Matrix N N ℂ) {R : Matrix N N ℂ}
    (hR : R.IsHermitian) (hW : ∀ i, (W i).IsHermitian) :
    (∑ i, ∑ j, challengerPair W R i j * (challengerPair W R i j)ᴴ) =
      ∑ i, W i * (R * (∑ j, W j * W j) * R) * W i := by
  simp only [challengerPair, Matrix.conjTranspose_mul, hR.eq, (hW _).eq,
    Matrix.sum_mul, Matrix.mul_sum,
    Matrix.mul_assoc]

theorem challengerPair_mass_exact (W : I → Matrix N N ℂ) {R : Matrix N N ℂ}
    (hR : R.IsHermitian) (hW : ∀ i, (W i).IsHermitian) :
    (∑ i, ∑ j, rectSquare (challengerPair W R i j)) =
      ((∑ i, W i * W i) * (R * (∑ i, W i * W i) * R)).trace.re := by
  simp only [rectSquare_trace_output, ← Complex.re_sum, ← Matrix.trace_sum,
    challengerPair_left_exact W hR hW]
  apply congrArg Complex.re
  simp only [Matrix.sum_mul, Matrix.trace_sum]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.trace_mul_comm _ (W i), ← Matrix.mul_assoc]

theorem challengerPair_marginals [DecidableEq N] (W : I → Matrix N N ℂ)
    (R ρ : Matrix N N ℂ) (hR : R.IsHermitian) (hW : ∀ i, (W i).IsHermitian)
    (hρ : (ρ - ∑ i, W i * W i).PosSemidef)
    (hc : (1 - R * (∑ i, W i * W i) * R).PosSemidef) :
    (ρ - ∑ i, ∑ j, challengerPair W R i j * (challengerPair W R i j)ᴴ).PosSemidef ∧
    (ρ - ∑ i, ∑ j, (challengerPair W R i j)ᴴ * challengerPair W R i j).PosSemidef := by
  have hl : (ρ - ∑ i, ∑ j, challengerPair W R i j * (challengerPair W R i j)ᴴ).PosSemidef := by
    rw [challengerPair_left_exact W hR hW]
    have hs := Matrix.posSemidef_sum univ fun i _ =>
      hc.mul_mul_conjTranspose_same (W i)
    simp only [(hW _).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sum_sub_distrib] at hs
    convert hρ.add hs using 1
    abel
  refine ⟨hl, ?_⟩
  simp only [challengerPair_reflect W hR hW] at hl ⊢
  rwa [Finset.sum_comm]

theorem challengerPair_mass_lower [DecidableEq N] (W : I → Matrix N N ℂ)
    (R ρ : Matrix N N ℂ) (hR : R.IsHermitian) (hW : ∀ i, (W i).IsHermitian)
    (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1) (e : ℝ) (he : 0 ≤ e)
    (hc : (1 - R * (∑ i, W i * W i) * R).PosSemidef)
    (hreg : R * (∑ i, W i * W i) * R = 1 - (e : ℂ) • (R * ρ * R)) :
    (∑ i, W i * W i).trace.re - e ≤ ∑ i, ∑ j, rectSquare (challengerPair W R i j) := by
  let A := ∑ i, W i * W i
  have htr : (A * (R * ρ * R)).trace = (ρ * (R * A * R)).trace := by
    calc
      _ = ((A * R) * (ρ * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρ * R) * (A * R)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcost := Comparison.re_trace_mul_nonneg hp hc
  change 0 ≤ (ρ * (1 - R * A * R)).trace.re at hcost
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, ht] at hcost
  have hcost' := mul_le_mul_of_nonneg_left (sub_nonneg.mp hcost) he
  rw [challengerPair_mass_exact W hR hW]
  change A.trace.re - e ≤ (A * (R * A * R)).trace.re
  rw [show R * A * R = 1 - (e : ℂ) • (R * ρ * R) from hreg]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr]
  linarith only [hcost']


section

variable [DecidableEq N]

/-- Inverse square root on the faithful support, with strictly positive regularizer. -/
noncomputable def challengerRoot (A ρ : Matrix N N ℂ) (s : ℝ) :=
  (CFC.sqrt (A + ((s ^ 2 : ℝ) : ℂ) • ρ))⁻¹

omit [Fintype I] [Fintype N] [DecidableEq N] in
theorem challenger_regularizer_pd (A ρ : Matrix N N ℂ) (hA : A.PosSemidef)
    (hρ : ρ.PosDef) {s : ℝ} (hs : 0 < s) : (A + ((s ^ 2 : ℝ) : ℂ) • ρ).PosDef := by
  have hh := hρ.smul (a := s ^ 2) (by positivity)
  refine Matrix.PosDef.posSemidef_add hA ?_
  have he : (s ^ 2 : ℝ) • ρ = ((s ^ 2 : ℝ) : ℂ) • ρ := by
    ext i j
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [← he]
  exact hh

omit [Fintype I] in
theorem challengerRoot_psd (A ρ : Matrix N N ℂ) (s : ℝ) :
    (challengerRoot A ρ s).PosSemidef := (CFC.sqrt_nonneg _).posSemidef.inv

omit [Fintype I] in
theorem challengerRoot_cap (A ρ : Matrix N N ℂ) (hA : A.PosSemidef)
    (hρ : ρ.PosDef) {s : ℝ} (hs : 0 < s) :
    let R := challengerRoot A ρ s
    (1 - R * A * R).PosSemidef := by
  apply inverse_root_cap (challenger_regularizer_pd A ρ hA hρ hs)
  rw [add_sub_cancel_left]
  exact hρ.posSemidef.smul (by exact_mod_cast (sq_nonneg s))

omit [Fintype I] in
theorem challengerRoot_split (A ρ : Matrix N N ℂ) (hA : A.PosSemidef)
    (hρ : ρ.PosDef) {s : ℝ} (hs : 0 < s) :
    let R := challengerRoot A ρ s
    R * A * R = 1 - ((s ^ 2 : ℝ) : ℂ) • (R * ρ * R) := by
  have he := inverse_root_sandwich (challenger_regularizer_pd A ρ hA hρ hs)
  let R := challengerRoot A ρ s
  change R * (A + ((s ^ 2 : ℝ) : ℂ) • ρ) * R = 1 at he
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul] at he
  change R * A * R = 1 - ((s ^ 2 : ℝ) : ℂ) • (R * ρ * R)
  rw [← he, add_sub_cancel_right]

omit [Fintype I] in
theorem challengerRoot_state_cap (A ρ : Matrix N N ℂ) (hA : A.PosSemidef)
    (hρ : ρ.PosDef) {s : ℝ} (hs : 0 < s) :
    let R := challengerRoot A ρ s
    (((s ^ 2)⁻¹ : ℝ) • (1 : Matrix N N ℂ) - R * ρ * R).PosSemidef := by
  let R := challengerRoot A ρ s
  have hsplit : R * A * R = 1 - ((s ^ 2 : ℝ) : ℂ) • (R * ρ * R) :=
    challengerRoot_split A ρ hA hρ hs
  have hR : R.IsHermitian := (challengerRoot_psd A ρ s).isHermitian
  have hh : (1 - ((s ^ 2 : ℝ) : ℂ) • (R * ρ * R)).PosSemidef := by
    rw [← hsplit]
    simpa only [hR.eq] using hA.mul_mul_conjTranspose_same R
  have hn := hh.smul (a := (((s ^ 2)⁻¹ : ℝ) : ℂ)) (by exact_mod_cast
    (show 0 ≤ (s ^ 2)⁻¹ by positivity))
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), Complex.ofReal_one, one_smul] at hn
  have he : ((s ^ 2)⁻¹ : ℝ) • (1 : Matrix N N ℂ) =
      (((s ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix N N ℂ) := by
    ext i j
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  change (((s ^ 2)⁻¹ : ℝ) • (1 : Matrix N N ℂ) - R * ρ * R).PosSemidef
  rw [he]
  exact hn

/-- The two original-state marginals and the mass floor of the actual product list. -/
theorem challengerPair_bounds (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef) {s : ℝ} (hs : 0 < s) :
    let A := ∑ i, W i * W i
    let R := challengerRoot A (X * X) s
    let U := challengerPair W R
    (X * X - ∑ i, ∑ j, U i j * (U i j)ᴴ).PosSemidef ∧
      (X * X - ∑ i, ∑ j, (U i j)ᴴ * U i j).PosSemidef ∧
      A.trace.re - s ^ 2 ≤ ∑ i, ∑ j, rectSquare (U i j) := by
  let A := ∑ i, W i * W i
  let R := challengerRoot A (X * X) s
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun i _ => by
    simpa only [(hW i).eq] using Matrix.posSemidef_conjTranspose_mul_self (W i)
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hR : R.IsHermitian := (challengerRoot_psd A (X * X) s).isHermitian
  have h := challengerRoot_cap A (X * X) hA hρ hs
  have hpair := challengerPair_marginals W R (X * X) hR hW hcap h
  exact ⟨hpair.1, hpair.2, challengerPair_mass_lower W R (X * X) hR hW hρ.posSemidef ht
    (s ^ 2) (sq_nonneg _) h (challengerRoot_split A (X * X) hA hρ hs)⟩

end

end Papers.LowTotalDegree.RevisedTensor
