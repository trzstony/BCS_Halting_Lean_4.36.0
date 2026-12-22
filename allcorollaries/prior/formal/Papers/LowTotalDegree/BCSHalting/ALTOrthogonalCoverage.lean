module

public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! Exact dimension loss of the spectral support cutoff used in the
ALT covering-family orthogonalization. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTOrthogonalCoverage

open Matrix ALTHermitianCoarea ALTTraceCoverage ALTNormalizedCoarea
open scoped ComplexOrder

theorem scalar_cutoff_loss (b x : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (_hx : 0 ≤ x) :
    (1 - (if b ^ 2 ≤ x then 1 else 0) : ℝ) ≤ (max (1 - √x) 0) ^ 2 + 2 * b := by
  by_cases h : b ^ 2 ≤ x
  · simp only [ite_eq_left h, sub_self]
    positivity
  · have h' : √x ≤ b := by
      rw [← Real.sqrt_sq hb]
      exact Real.sqrt_le_sqrt (le_of_not_ge h)
    have hp : 1 - √x ≥ 0 := sub_nonneg.mpr (h'.trans hb')
    rw [ite_eq_right h, sub_zero, max_eq_left hp]
    nlinarith [sq_nonneg (√x)]

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem trace_cutoff_loss (S : Mat) (hS : S.PosSemidef)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    traceR (1 - spectralCut hS.isHermitian (b ^ 2)) ≤
      deficit hS + 2 * b * Fintype.card n := by
  let U := hS.isHermitian.eigenvectorUnitary
  let v := hS.isHermitian.eigenvalues
  let w (i : n) : ℝ := if b ^ 2 ≤ v i then 1 else 0
  have hCut : spectralCut hS.isHermitian (b ^ 2) =
      basis U (BaseSchmidtMismatch.weight w) := by
    unfold spectralCut
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      simp [BaseSpectralCutEstimate.cut, BaseSpectralLayer.bit, ALTSpectralCoarea.cut,
        BaseSchmidtMismatch.weight, w, v]
    · simp [BaseSpectralCutEstimate.cut, BaseSchmidtMismatch.weight, h]
  have hOne : (1 : Mat) = basis U (BaseSchmidtMismatch.weight (fun _ => 1)) := by
    rw [weight_one, map_one]
  rw [hCut, hOne, ← map_sub, ALTSpectralCutOrder.weight_sub, traceR_basis, traceR_weight]
  unfold deficit
  have hh (i : n) : 1 - w i ≤ (max (1 - √(v i)) 0) ^ 2 + 2 * b :=
    scalar_cutoff_loss b (v i) hb hb' (hS.eigenvalues_nonneg i)
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans_eq ?_
  simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_comm, v]

theorem normalized_cutoff_loss [Nonempty n] (S : Mat) (hS : S.PosSemidef)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    normalizedTrace (1 - spectralCut hS.isHermitian (b ^ 2)) ≤
      deficit hS / Fintype.card n + 2 * b := by
  have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold normalizedTrace
  change traceR _ / _ ≤ _
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  exact trace_cutoff_loss S hS b hb hb'

end Papers.LowTotalDegree.BCSHalting.ALTOrthogonalCoverage
