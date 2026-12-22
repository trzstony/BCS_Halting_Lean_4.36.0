module

public import Papers.LowTotalDegree.MixedBlockEvents
import Mathlib.Tactic

/-! Original-space comparison chains for the projective recovery in Section 9.
The rectangular Gram-vector construction is adapted from `StrategyDistance`;
here the path has five edges and the unit-state normalization is unnecessary. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryDistance

open Matrix Finset Comparison StrategyMatrix Cslib.Quantum
open MixedBlock (prob)
open Papers.LowTotalDegree.Dilation
open scoped MatrixOrder ComplexOrder Kronecker

section Rectangular
variable {ι κ C : Type} [Fintype ι] [Fintype κ] [Fintype C]

private noncomputable def rectLeft (Z : Matrix ι κ ℂ) (M : C → Matrix ι ι ℂ) :
    PiLp 2 (fun _ : C => EuclideanSpace ℂ (ι × κ)) :=
  WithLp.toLp 2 fun a => hs (M a * Z)

private noncomputable def rectRight (Z : Matrix ι κ ℂ) (N : C → Matrix κ κ ℂ) :
    PiLp 2 (fun _ : C => EuclideanSpace ℂ (ι × κ)) :=
  WithLp.toLp 2 fun a => hs (Z * N a)

private lemma hs_inner (Z W : Matrix ι κ ℂ) : inner ℂ (hs Z) (hs W) = (Zᴴ * W).trace := by
  rw [trace_conjTranspose_mul_eq_dot]
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma rect_inner (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} (hM : ∀ a, (M a).IsHermitian)
    (N : C → Matrix κ κ ℂ) :
    (inner ℂ (rectLeft Z M) (rectRight Z N)).re =
      ∑ a, (M a * Z * N a * Zᴴ).trace.re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (inner ℂ (hs (M a * Z)) (hs (Z * N a))).re = _
  rw [hs_inner, conjTranspose_mul, (hM a).eq, Matrix.mul_assoc, trace_mul_comm Zᴴ]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι] [DecidableEq κ]

private lemma pow_sub_psd {M : C → Matrix ι ι ℂ} (hM : IsPOVM M) (a : C) :
    (M a - M a * M a).PosSemidef := by
  classical
  have hsum : (∑ b ∈ univ.erase a, M b) + M a = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ a)).trans hM.2
  have hR : (1 - M a).PosSemidef := by
    rw [← hsum, add_sub_cancel_right]
    exact posSemidef_sum _ fun b _ => hM.1 b
  let S := CFC.sqrt (M a)
  have hS : Sᴴ = S := Merge.sqrt_herm (M a)
  have hS₂ : S * S = M a := Merge.sqrt_sq (hM.1 a)
  have h := hR.conjTranspose_mul_mul_same S
  rw [hS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hS₂, ← hS₂,
    show S * (S * S) * S = (S * S) * (S * S) by simp only [Matrix.mul_assoc]] at h
  simpa only [hS₂] using h

omit [DecidableEq κ] in
private lemma rect_left_norm (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} (hM : IsPOVM M) :
    ‖rectLeft Z M‖ ^ 2 ≤ (Zᴴ * Z).trace.re := by
  have hP : (1 - ∑ a, M a * M a).PosSemidef := by
    rw [← hM.2, ← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun a _ => pow_sub_psd hM a
  have h := (Complex.nonneg_iff.mp (hP.conjTranspose_mul_mul_same Z).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum] at h
  rw [PiLp.norm_sq_eq_of_L2]
  refine (le_of_eq ?_).trans (sub_nonneg.mp h)
  apply Finset.sum_congr rfl
  intro a _
  change ‖hs (M a * Z)‖ ^ 2 = _
  rw [hs_norm_sq, conjTranspose_mul, (hM.1 a).isHermitian.eq]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma rect_right_norm (Z : Matrix ι κ ℂ) {N : C → Matrix κ κ ℂ} (hN : IsPOVM N) :
    ‖rectRight Z N‖ ^ 2 ≤ (Zᴴ * Z).trace.re := by
  have h := rect_left_norm Zᴴ hN
  rw [conjTranspose_conjTranspose, trace_mul_comm Z, PiLp.norm_sq_eq_of_L2] at h
  rw [PiLp.norm_sq_eq_of_L2]
  refine (le_of_eq ?_).trans h
  apply Finset.sum_congr rfl
  intro a _
  change ‖hs (Z * N a)‖ ^ 2 = ‖hs (N a * Zᴴ)‖ ^ 2
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (hN.1 a).isHermitian.eq, trace_mul_comm]

private noncomputable def leftExt (Z : Matrix ι κ ℂ) (M : C → Matrix ι ι ℂ) :=
  ext3 (rectLeft Z M) (Pi.single 0 (↑(√((Zᴴ * Z).trace.re - ‖rectLeft Z M‖ ^ 2)) : ℂ))

private noncomputable def rightExt (Z : Matrix ι κ ℂ) (N : C → Matrix κ κ ℂ) :=
  ext3 (rectRight Z N) (Pi.single 1 (↑(√((Zᴴ * Z).trace.re - ‖rectRight Z N‖ ^ 2)) : ℂ))

private lemma rect_ext_sq (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} {N : C → Matrix κ κ ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) :
    ‖leftExt Z M - rightExt Z N‖ ^ 2 = 2 * rectLoss Z M N := by
  have he := ext_dist_sq (𝕜 := ℂ) (rect_left_norm Z hM) (rect_right_norm Z hN)
    (by decide : (0 : Fin 3) ≠ 1)
  change ‖leftExt Z M - rightExt Z N‖ ^ 2 =
    2 * (_ - (inner ℂ (rectLeft Z M) (rectRight Z N)).re) at he
  rw [rect_inner Z (fun a => (hM.1 a).isHermitian) N, ← rectLoss] at he
  exact he

/-- Five alternating links, all on the same rectangular bipartite vector. -/
theorem rect_chain5 (Z : Matrix ι κ ℂ)
    {M₀ M₁ M₂ : C → Matrix ι ι ℂ} {N₀ N₁ N₂ : C → Matrix κ κ ℂ}
    (hM₀ : IsPOVM M₀) (hM₁ : IsPOVM M₁) (hM₂ : IsPOVM M₂)
    (hN₀ : IsPOVM N₀) (hN₁ : IsPOVM N₁) (hN₂ : IsPOVM N₂) :
    rectLoss Z M₀ N₂ ≤ 5 * (rectLoss Z M₀ N₀ + rectLoss Z M₁ N₀ +
      rectLoss Z M₁ N₁ + rectLoss Z M₂ N₁ + rectLoss Z M₂ N₂) := by
  let A := leftExt Z M₀
  let B := rightExt Z N₀
  let C := leftExt Z M₁
  let D := rightExt Z N₁
  let E := leftExt Z M₂
  let F := rightExt Z N₂
  let a := ‖A - B‖
  let b := ‖C - B‖
  let c := ‖C - D‖
  let d := ‖E - D‖
  let e := ‖E - F‖
  have htotal : ‖A - F‖ ≤ a + b + c + d + e := by
    have h₀ := norm_sub_le_norm_sub_add_norm_sub A B F
    have h₁ := norm_sub_le_norm_sub_add_norm_sub B C F
    have h₂ := norm_sub_le_norm_sub_add_norm_sub C D F
    have h₃ := norm_sub_le_norm_sub_add_norm_sub D E F
    rw [norm_sub_rev B C] at h₁
    rw [norm_sub_rev D E] at h₃
    change ‖A - F‖ ≤ a + ‖B - F‖ at h₀
    change ‖B - F‖ ≤ b + ‖C - F‖ at h₁
    change ‖C - F‖ ≤ c + ‖D - F‖ at h₂
    change ‖D - F‖ ≤ d + e at h₃
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htotal 2
  have hbound : (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
      sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]
  have hfinal := hsq.trans hbound
  dsimp only [a, b, c, d, e, A, B, C, D, E, F] at hfinal
  rw [rect_ext_sq Z hM₀ hN₂, rect_ext_sq Z hM₀ hN₀, rect_ext_sq Z hM₁ hN₀,
    rect_ext_sq Z hM₁ hN₁, rect_ext_sq Z hM₂ hN₁, rect_ext_sq Z hM₂ hN₂] at hfinal
  linarith

end Rectangular

section DensityEvents

variable {ι κ A B C D : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- A density-matrix event is the sum of its probabilities on the square-root columns. -/
theorem prob_eq_columns {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) :
    prob ρ M N bad = ∑ i, EndToEnd.pr (hs (MixedDensity.column hρ i)) M N bad :=
  (MixedDensity.column_event hρ M N bad).symm

/-- Grouping answer outcomes pushes the predicates back exactly on the same density. -/
theorem prob_map {ρ : Density} (hρ : ρ.PosSemidef) [DecidableEq C] [DecidableEq D]
    (M : POVM A ι) (N : POVM B κ) (f : A → C) (g : B → D) (bad : C → D → Prop) :
    prob ρ (mapOutcome f M) (mapOutcome g N) bad = prob ρ M N (fun a b => bad (f a) (g b)) := by
  rw [prob_eq_columns hρ, prob_eq_columns hρ]
  exact sum_congr rfl fun i _ => pr_mapOutcome _ f g M N bad

/-- A positive density gives nonnegative weight for each answer pair. -/
theorem pair_mass_nonneg {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ)
    (a : A) (b : B) : 0 ≤ ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re := by
  rw [← MixedDensity.column_pairing hρ, Complex.re_sum]
  exact sum_nonneg fun i _ => (M.kronecker N).prob_nonneg _ (a, b)

open scoped Classical in
/-- A pointwise implication gives an event probability inequality. -/
theorem prob_mono {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) {bad worse : A → B → Prop}
    (h : ∀ a b, bad a b → worse a b) :
    prob ρ M N bad ≤ prob ρ M N worse := by
  unfold prob
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases hab : bad a b
  · simp [hab, h a b hab]
  · simp only [hab, ite_false]
    split_ifs
    · exact pair_mass_nonneg hρ M N a b
    · exact le_rfl

open scoped Classical in
theorem prob_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    0 ≤ prob ρ M N bad := by
  unfold prob
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split_ifs
  · exact pair_mass_nonneg hρ M N a b
  · exact le_rfl

open scoped Classical in
/-- A union bound for two readouts of one common joint outcome. -/
theorem prob_union_le {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) {bad bad₁ bad₂ : A → B → Prop}
    (h : ∀ a b, bad a b → bad₁ a b ∨ bad₂ a b) :
    prob ρ M N bad ≤ prob ρ M N bad₁ + prob ρ M N bad₂ := by
  unfold prob
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have hn := pair_mass_nonneg hρ M N a b
  by_cases hab : bad a b <;> by_cases h₁ : bad₁ a b <;> by_cases h₂ : bad₂ a b <;>
    simp only [hab, h₁, h₂, ite_true, ite_false] <;>
    first | linarith | exact False.elim ((h a b hab).elim h₁ h₂)

private theorem disagreement_columns {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM C ι) (N : POVM C κ) :
    prob ρ M N (· ≠ ·) = ∑ i, rectLoss (MixedDensity.column hρ i) M.effect
      (transposePOVM N).effect := by
  rw [prob_eq_columns hρ]
  refine sum_congr rfl fun i _ => ?_
  have he := rectLoss_eq_pr (hs (MixedDensity.column hρ i)) M N
  rwa [coeff_hs, eq_comm] at he

private theorem povm_effect (M : POVM C ι) : IsPOVM M.effect := ⟨M.posSemidef, M.sum_effect⟩

/-- Three alternating links of arbitrary POVMs on the unchanged mixed state. -/
theorem chain3 {ρ : Density} (hρ : ρ.PosSemidef)
    (M₀ M₁ : POVM C ι) (N₀ N₁ : POVM C κ) :
    prob ρ M₀ N₁ (· ≠ ·) ≤ 3 * (prob ρ M₀ N₀ (· ≠ ·) + prob ρ M₁ N₀ (· ≠ ·) +
      prob ρ M₁ N₁ (· ≠ ·)) := by
  simp only [disagreement_columns hρ, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact rect_chain3 _ (povm_effect M₀) (povm_effect (transposePOVM N₀))
    (povm_effect M₁) (povm_effect (transposePOVM N₁))

/-- Five alternating links of arbitrary POVMs on the unchanged mixed state. -/
theorem chain5 {ρ : Density} (hρ : ρ.PosSemidef)
    (M₀ M₁ M₂ : POVM C ι) (N₀ N₁ N₂ : POVM C κ) :
    prob ρ M₀ N₂ (· ≠ ·) ≤ 5 * (prob ρ M₀ N₀ (· ≠ ·) + prob ρ M₁ N₀ (· ≠ ·) +
      prob ρ M₁ N₁ (· ≠ ·) + prob ρ M₂ N₁ (· ≠ ·) + prob ρ M₂ N₂ (· ≠ ·)) := by
  simp only [disagreement_columns hρ, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact rect_chain5 _ (povm_effect M₀) (povm_effect M₁) (povm_effect M₂)
    (povm_effect (transposePOVM N₀)) (povm_effect (transposePOVM N₁))
    (povm_effect (transposePOVM N₂))

end DensityEvents
end Papers.LowTotalDegree.BCSHalting.RecoveryDistance
