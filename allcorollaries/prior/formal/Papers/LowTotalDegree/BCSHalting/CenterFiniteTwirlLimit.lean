module
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
public import Papers.LowTotalDegree.BCSHalting.CenterWalkEnergy
import Mathlib.Tactic

/-! The finite center-expectation upgrade: commuting with every bounded
coordinate choice of internal unitaries controls the worst commutator
per coordinate, without a bound on the sizes of the twirling families. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterFiniteTwirlLimit
open Filter Finset Matrix TracialMatrixQuotient TracialActionGeometry
open CenterSignRounding CenterWalkEnergy
open scoped Topology Matrix.Norms.Frobenius BigOperators

variable {ι : Type} (dim : ι → ℕ) (l : Filter ι)
variable {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable (U : ∀ i, S i → unitary (M dim i))

theorem norm_dist_of_average (I : Type) [Fintype I] [Nonempty I] (i : ι)
    (X Y : M dim i) (Z : I → M dim i)
    (hY : Y = ((Fintype.card I : ℝ)⁻¹) • ∑ j, Z j)
    (e : ℝ) (hZ : ∀ j, ‖X - Z j‖ ≤ e) :
    ‖X - Y‖ ≤ e := by
  let c := (Fintype.card I : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hx : c • ∑ j : I, X = X := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    change ((Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ)) • X = X
    rw [inv_mul_cancel₀ hn, one_smul]
  rw [hY]
  change ‖X - c • ∑ j, Z j‖ ≤ e
  conv_lhs => rw [← hx]
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hs : ‖∑ j, (X - Z j)‖ ≤ (Fintype.card I : ℝ) * e := by
    exact (norm_sum_le _ _).trans
      ((sum_le_sum fun j _ => hZ j).trans_eq (by simp [nsmul_eq_mul]))
  exact (mul_le_mul_of_nonneg_left hs hc).trans_eq (by
    rw [← mul_assoc]
    dsimp [c]
    rw [inv_mul_cancel₀ hn, one_mul])

theorem twirl_tendsto (X Y : BSeq dim)
    (hy : ∀ i, Y.val i = ((Fintype.card (S i) : ℝ)⁻¹) •
      ∑ j, CenterSpectralContraction.conjugate (U i j) (X.val i))
    (hcomm : ∀ j : ∀ i, S i, Commute
      (q dim l (unitaryMatrix dim (fun i => U i (j i)))) (q dim l X)) :
    q dim l X = q dim l Y := by
  classical
  let D (i : ι) (s : S i) := ‖(U i s : M dim i) * X.val i - X.val i * (U i s : M dim i)‖
  have hMax (i : ι) : ∃ s : S i, ∀ t, D i t ≤ D i s := by
    obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (S i)) (D i) univ_nonempty
    exact ⟨j, fun t => hj t (mem_univ t)⟩
  choose j hj using hMax
  have hc := (commute_iff_vanishing dim l (unitaryMatrix dim (fun i => U i (j i))) X).1 (hcomm j)
  apply (q_eq_iff dim l X Y).2
  apply tendsto_const_nhds.squeeze hc (fun i => norm₂_nonneg dim i _)
  intro i
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h (s : S i) :
      ‖X.val i - CenterSpectralContraction.conjugate (U i s) (X.val i)‖ ≤ D i (j i) := by
    rw [norm_sub_rev, ← commutator_conjugate_norm]
    exact hj i s
  exact norm_dist_of_average dim _ i (X.val i) (Y.val i) _ (hy i) _ h

end Papers.LowTotalDegree.BCSHalting.CenterFiniteTwirlLimit
