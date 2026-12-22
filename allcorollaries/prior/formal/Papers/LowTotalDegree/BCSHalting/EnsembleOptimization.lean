module

public import Papers.LowTotalDegree.Comparison
public import Papers.LowTotalDegree.RevisedTensor.RankOneExtraction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Attainment of the genuine finite PSD ensemble minimization, including
the option type for the extra abstaining outcome. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {N L : Type*} [Fintype N] [Fintype L]

def Ensemble (ρ : Matrix N N ℂ) (W : L → Matrix N N ℂ) : Prop :=
  (∀ l, (W l).PosSemidef) ∧ ∑ l, W l = ρ

noncomputable def ensembleCost (C W : L → Matrix N N ℂ) : ℝ :=
  ∑ l, (C l * W l).trace.re

omit [Fintype N] in
theorem ensemble_compact [Finite N] (ρ : Matrix N N ℂ) :
    IsCompact {W : L → Matrix N N ℂ | Ensemble ρ W} := by
  classical
  let _ := Fintype.ofFinite N
  let _ : ProperSpace (Matrix N N ℂ) := FiniteDimensional.proper ℂ _
  have hbox : IsCompact (Set.univ.pi fun _ : L => Metric.closedBall (0 : Matrix N N ℂ) ‖ρ‖) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hpos : IsClosed (⋂ l, (fun W : L → Matrix N N ℂ => W l) ⁻¹'
      {M : Matrix N N ℂ | M.PosSemidef}) :=
    isClosed_iInter fun l => (isClosed_setOfPred_posSemidef (n := N) (R := ℂ)).preimage
      (continuous_apply l)
  have hsum : IsClosed {W : L → Matrix N N ℂ | ∑ l, W l = ρ} :=
    isClosed_eq (continuous_finsetSum _ fun l _ => continuous_apply l) continuous_const
  refine hbox.of_isClosed_subset ?_ ?_
  · have he : {W : L → Matrix N N ℂ | Ensemble ρ W} =
        (⋂ l, (fun W : L → Matrix N N ℂ => W l) ⁻¹' {M : Matrix N N ℂ | M.PosSemidef}) ∩
          {W : L → Matrix N N ℂ | ∑ l, W l = ρ} := by
      ext W
      simp [Ensemble]
    rw [he]
    exact hpos.inter hsum
  · intro W hW l _
    rw [Metric.mem_closedBall, dist_zero_right]
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (hW.1 l).nonneg
    rw [← hW.2, ← Finset.add_sum_erase _ _ (mem_univ l)]
    exact le_add_of_nonneg_right (posSemidef_sum _ fun j _ => hW.1 j).nonneg

theorem ensembleCost_continuous (C : L → Matrix N N ℂ) :
    Continuous (ensembleCost C) := by
  unfold ensembleCost
  refine continuous_finsetSum _ fun l _ => Complex.continuous_re.comp ?_
  exact (continuous_const.matrix_mul (continuous_apply l)).matrix_trace

theorem ensemble_minimizer (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef)
    (C : L → Matrix N N ℂ) (l₀ : L) :
    ∃ W, Ensemble ρ W ∧ ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V := by
  classical
  let V (l : L) := if l = l₀ then ρ else 0
  have hV : Ensemble ρ V := by
    constructor
    · intro l
      by_cases h : l = l₀
      · simpa only [V, h, ite_eq_left] using hρ
      · simpa only [V, h, ite_false] using (Matrix.PosSemidef.zero : (0 : Matrix N N ℂ).PosSemidef)
    · simp [V]
  obtain ⟨W, hW, hopt⟩ := (ensemble_compact (L := L) ρ).exists_isMinOn
    (f := ensembleCost C) ⟨V, hV⟩ (ensembleCost_continuous C).continuousOn
  exact ⟨W, hW, fun U hU => hopt hU⟩

/-- Moving any positive part to a different label cannot improve an optimal ensemble. -/
theorem optimal_ensemble_move (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    (i j : L) (D : Matrix N N ℂ) (hD : D.PosSemidef) (hcap : (W i - D).PosSemidef) :
    (C i * D).trace.re ≤ (C j * D).trace.re := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rfl
  let A (l : L) : Matrix N N ℂ := if l = i then D else 0
  let B (l : L) : Matrix N N ℂ := if l = j then D else 0
  let V (l : L) := W l - A l + B l
  have hV : Ensemble ρ V := by
    constructor
    · intro l
      by_cases hi : l = i
      · subst l
        simpa [V, A, B, hij] using hcap
      by_cases hj : l = j
      · subst l
        simpa [V, A, B, hij.symm] using (hW.1 j).add hD
      · simpa [V, A, B, hi, hj] using hW.1 l
    · simp only [V, sum_add_distrib, sum_sub_distrib, hW.2]
      simp [A, B]
  have h := hmin V hV
  have hA : (∑ l, (C l * A l).trace.re) = (C i * D).trace.re := by
    calc
      _ = ∑ l, if l = i then (C i * D).trace.re else 0 := by
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : l = i
        · subst l
          simp [A]
        · simp [A, hl]
      _ = _ := by simp
  have hB : (∑ l, (C l * B l).trace.re) = (C j * D).trace.re := by
    calc
      _ = ∑ l, if l = j then (C j * D).trace.re else 0 := by
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : l = j
        · subst l
          simp [B]
        · simp [B, hl]
      _ = _ := by simp
  simp only [ensembleCost, V, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, sum_add_distrib, sum_sub_distrib, hA, hB] at h
  linarith only [h]

/-- When a label contains a positive squared coefficient, its cost is
pointwise minimal on the directions in the range of that coefficient. -/
theorem optimal_ensemble_range_minimum (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    (i j : L) (Z : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZi : Z * Z = W i)
    (u : N → ℂ) (hR : ∃ v : N → ℂ, Z *ᵥ v = u) :
    realForm (C i) u u ≤ realForm (C j) u u := by
  by_cases hu : u = 0
  · subst u
    simp [realForm]
  obtain ⟨r, hr, hrem, _⟩ := extract_rank_one hZ hu hR
  let D : Matrix N N ℂ := (r : ℂ) • vecMulVec u (star u)
  have hD : D.PosSemidef := by
    change (r • vecMulVec u (star u)).PosSemidef
    exact (Matrix.posSemidef_vecMulVec_self_star u).smul hr.le
  have hc := optimal_ensemble_move ρ C W hW hmin i j D hD (hZi ▸ hrem)
  have he (E : Matrix N N ℂ) : (E * D).trace.re = r * realForm E u u := by
    simp only [D, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, realForm, dotProduct_comm]
  rw [he, he] at hc
  exact le_of_mul_le_mul_left hc hr

section Abstention

variable {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq N]

/-- The manuscript's objective, with `none` encoding abstention. -/
noncomputable def abstainingCosts (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) :
    Option (Q → A) → Matrix N N ℂ
  | none => ((1 / 8 : ℝ) : ℂ) • 1
  | some g => 1 - ∑ x, (p x : ℂ) • M x (g x)

omit [Fintype L] in
open scoped Classical in
theorem optimal_abstention_no_prediction
    (ρ : Matrix N N ℂ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    (Z : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZn : Z * Z = W none)
    (u : N → ℂ) (hR : ∃ v : N → ℂ, Z *ᵥ v = u)
    (hu : realForm (1 : Matrix N N ℂ) u u = 1) (g : Q → A) :
    ∑ x, p x * realForm (M x (g x)) u u ≤ 7 / 8 := by
  have h := optimal_ensemble_range_minimum ρ (abstainingCosts p M) W hW hmin
    none (some g) Z hZ hZn u hR
  have h₁ : realForm (abstainingCosts p M none) u u = 1 / 8 := by
    unfold abstainingCosts
    simp only [realForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hu ⊢
    rw [hu, mul_one]
  have h₂ : realForm (abstainingCosts p M (some g)) u u =
      1 - ∑ x, p x * realForm (M x (g x)) u u := by
    unfold abstainingCosts
    simp only [realForm, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.sum_mulVec,
      dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hu ⊢
    rw [hu]
  rw [h₁, h₂] at h
  linarith only [h]

end Abstention

end Papers.LowTotalDegree.BCSHalting
