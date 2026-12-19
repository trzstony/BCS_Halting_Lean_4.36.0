module

public import Papers.LowTotalDegree.BCSHalting.AbstentionDefect
public import Papers.LowTotalDegree.BCSHalting.AbstentionRoot
public import Papers.LowTotalDegree.BCSHalting.EnsembleDefect
import Mathlib.Tactic

/-! Complete derivation of the manuscript's abstention mass bound (e5). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A S G : Type*} [Fintype N] [Fintype Q] [Fintype A]
  [Fintype S] [Fintype G] [Nonempty A]

open scoped Classical in
theorem optimal_abstention_mass
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ V, Ensemble (X * X) V →
      ensembleCost (abstainingCosts law.point M) W ≤
        ensembleCost (abstainingCosts law.point M) V) :
    let s := ∑ g : Q → A, (abstainingCosts law.point M (some g) * W (some g)).trace.re
    (W none).trace.re ≤ (2 : ℝ) ^ 96 * (√(blockDefect law.point M X) + 25 * √s) ^ 2 := by
  let C := abstainingCosts law.point M
  let s := ∑ g : Q → A, (C (some g) * W (some g)).trace.re
  let Y := CFC.sqrt (∑ g : Q → A, W (some g))
  let Z := CFC.sqrt (W none)
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hY2 : Y * Y = ∑ g : Q → A, W (some g) := CFC.sqrt_mul_sqrt_self _
    (Matrix.posSemidef_sum _ fun g _ => hW.1 (some g)).nonneg
  have hZ2 : Z * Z = W none := CFC.sqrt_mul_sqrt_self _ (hW.1 none).nonneg
  have hstate : X * X = Y * Y + Z * Z := by
    rw [hY2, hZ2, add_comm, ← Fintype.sum_option]
    exact hW.2.symm
  have he (g : Q → A) :=
    abstaining_table_is_effect law.point law.point_nonneg law.point_total M hM g
  have hs : 0 ≤ s := Finset.sum_nonneg fun g _ =>
    Comparison.re_trace_mul_nonneg (he g).1 (hW.1 (some g))
  obtain ⟨P, hP, _, hPZ, hZP, hnorm⟩ := optimal_abstention_overlap (X * X)
    law.point law.point_nonneg law.point_total M hM W hW hmin
  let a := √(hsSquare (P * Y))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 ≤ 64 * s := by
    rw [Real.sq_sqrt (hsSquare_nonneg _)]
    exact hnorm
  have hclose := abstention_root_close hX hY hZ hP hPZ hZP hstate
  have hy := ensemble_cost_controls_defect law.point law.point_nonneg law.point_total
    M hM (fun g => W (some g)) (fun g => hW.1 (some g))
  exact optimal_abstention_defect_mass law f B hB hcoll M hM havg hZ hs ha ha2 hy
    hclose W hW hmin hZ2

end Papers.LowTotalDegree.BCSHalting
