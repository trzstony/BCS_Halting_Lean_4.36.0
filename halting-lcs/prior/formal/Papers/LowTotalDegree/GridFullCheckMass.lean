module

public import Papers.LowTotalDegree.GridCheckOperator
public import Papers.LowTotalDegree.GridCompressionError
import Mathlib.Tactic

/-! The full-list mass step of (M6), before discarding unequal answers. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {N A I Q : Type*} [Fintype N] [Fintype A] [Fintype I] [Fintype Q]

omit [Fintype I] [Fintype Q] in
/-- Summing both appended outcomes leaves their common Gram matrix on
both sides of the squared norm. -/
theorem full_sandwich_mass (L : A → Matrix N N ℂ) (W : Matrix N N ℂ) :
    let T := ∑ a, (L a)ᴴ * L a
    (∑ a, ∑ b, rectSquare (L a * W * (L b)ᴴ)) = (T * W * T * Wᴴ).trace.re := by
  dsimp only
  simp only [right_gram_collapse]
  have h a : ((L a * W) * (∑ b, (L b)ᴴ * L b) * (L a * W)ᴴ).trace =
      ((L a)ᴴ * L a * W * (∑ b, (L b)ᴴ * L b) * Wᴴ).trace := by
    rw [Matrix.conjTranspose_mul, show L a * W * (∑ b, (L b)ᴴ * L b) * (Wᴴ * (L a)ᴴ) =
      (L a * W * (∑ b, (L b)ᴴ * L b) * Wᴴ) * (L a)ᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]

omit [Fintype Q] in
/-- The loss of the full list is bounded by the two square-state marginals.
No equality of the outcome indices has been enforced at this stage. -/
theorem full_list_mass_loss [DecidableEq N]
    (L : A → Matrix N N ℂ) (W : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (hT : (1 - ∑ a, (L a)ᴴ * L a).PosSemidef)
    (hl : (ρ - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (ρ - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    (∑ i, rectSquare (W i)) - (∑ i, ∑ a, ∑ b, rectSquare (L a * W i * (L b)ᴴ)) ≤
      2 * (ρ * (1 - ∑ a, (L a)ᴴ * L a)).trace.re := by
  let T : Matrix N N ℂ := ∑ a, (L a)ᴴ * L a
  let D : Matrix N N ℂ := 1 - T
  have hD : D.PosSemidef := hT
  have hsplit (Y : Matrix N N ℂ) :
      rectSquare Y - (T * Y * T * Yᴴ).trace.re =
      (D * (Y * Yᴴ)).trace.re + (T * (Y * D * Yᴴ)).trace.re := by
    rw [rectSquare_trace_output]
    simp only [D, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub,
      Complex.sub_re, Matrix.mul_assoc]
    ring
  have hleft : (∑ i, (D * (W i * (W i)ᴴ)).trace.re) ≤ (ρ * D).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, Matrix.trace_mul_comm ρ D]
    exact Joint.re_trace_mul_mono hD hl
  have hright (i : I) : (T * (W i * D * (W i)ᴴ)).trace.re ≤
      (D * ((W i)ᴴ * W i)).trace.re := by
    have hi := Joint.re_trace_mul_mono' (hD.mul_mul_conjTranspose_same (W i)) hD
    rw [Matrix.one_mul, Matrix.trace_mul_comm (W i * D) (W i)ᴴ] at hi
    simpa only [Matrix.mul_assoc, Matrix.trace_mul_comm (D) ((W i)ᴴ * W i)] using hi
  have hrightTotal : (∑ i, (T * (W i * D * (W i)ᴴ)).trace.re) ≤ (ρ * D).trace.re := by
    refine (sum_le_sum fun i _ => hright i).trans ?_
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, Matrix.trace_mul_comm ρ D]
    exact Joint.re_trace_mul_mono hD hr
  simp only [full_sandwich_mass, ← sum_sub_distrib]
  change (∑ i, (rectSquare (W i) - (T * W i * T * (W i)ᴴ).trace.re)) ≤
    2 * (ρ * D).trace.re
  simp only [hsplit, sum_add_distrib, two_mul]
  exact add_le_add hleft hrightTotal

omit [Fintype I] [Fintype Q] in
/-- The state-adjusted Kraus Gram deficit is paid by the gap between the
envelope and the original channel output, with no eigenvalue loss. -/
theorem stateCheck_gram_trace_cost [DecidableEq N]
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) :
    let L := stateCheckFactor K X
    ((X * X) * (1 - ∑ a, (L a)ᴴ * L a)).trace.re ≤
      (checkEnvelope K (X * X) - checkChannel K (X * X)).trace.re := by
  let ρ := X * X
  let H := checkEnvelope K ρ
  let R := (CFC.sqrt H)⁻¹
  let C := checkChannel K ρ
  have hρ : ρ.PosDef := by
    simpa only [ρ, hX.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hH := checkEnvelope_posDef K hρ
  have hR : R.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.inv.isHermitian
  have hL (a : A) : (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a =
      R * (K a * ρ * K a) * R := by
    change (X * K a * R)ᴴ * (X * K a * R) = _
    simp only [ρ, Matrix.conjTranspose_mul, hR.eq, hX.isHermitian.eq, (hK a).eq, Matrix.mul_assoc]
  change (ρ * (1 - ∑ a, (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a)).trace.re ≤
    (H - C).trace.re
  rw [show (∑ a, (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a) = R * C * R by
    simp only [hL, C, checkChannel, Matrix.mul_sum, Matrix.sum_mul]]
  have hSand : R * H * R = 1 := inverse_root_sandwich hH
  rw [show 1 - R * C * R = R * (H - C) * R by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hSand]]
  rw [Matrix.trace_mul_comm ρ, show R * (H - C) * R * ρ = (R * (H - C)) * (R * ρ) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (R * (H - C))]
  rw [show R * ρ * (R * (H - C)) = (R * ρ * R) * (H - C) by simp only [Matrix.mul_assoc]]
  have h := Joint.re_trace_mul_mono' (checkEnvelope_channel K hK hρ.posSemidef)
    (inverse_root_cap hH (checkEnvelope_state K ρ))
  rwa [Matrix.one_mul] at h

omit [Fintype I] [Fintype Q] in
/-- The reversed envelope difference has the same trace cost because the
Kraus channel preserves trace. -/
theorem checkEnvelope_reversed_trace [DecidableEq N] (K : A → Matrix N N ℂ)
    (hK1 : ∑ a, K a * K a = 1) (ρ : Matrix N N ℂ) :
    (checkEnvelope K ρ - checkChannel K ρ).trace.re =
      (checkEnvelope K ρ - ρ).trace.re := by
  have he : (checkChannel K ρ).trace = ρ.trace := by
    unfold checkChannel
    simp only [Matrix.trace_sum]
    calc
      _ = ∑ a, (ρ * (K a * K a)).trace := by
        refine sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ρ.trace := by rw [← Matrix.trace_sum, ← Matrix.mul_sum, hK1, Matrix.mul_one]
  simp only [Matrix.trace_sub, Complex.sub_re, he]

end Papers.LowTotalDegree.Grid
