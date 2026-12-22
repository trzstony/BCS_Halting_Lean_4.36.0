module

public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! Permutation representations preserve multiplication and convert
normalized Hamming distance into normalized Hilbert–Schmidt distance.
This is the implication from sofic approximability to the unitary
quotient notion used for the separated mark. -/

@[expose] public noncomputable section

namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSoficBridge

open Matrix Finset Filter Topology SlofstraSixRows BaseRestrictionGap
open scoped BigOperators Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def permToUnitary : Equiv.Perm n →* U n where
  toFun g := ⟨g⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  map_one' := Subtype.ext (Matrix.permMatrixHom (R := ℂ)).map_one
  map_mul' g h := Subtype.ext ((Matrix.permMatrixHom (R := ℂ)).map_mul g h)

omit [DecidableEq n] in
def hamming (a b : Equiv.Perm n) : ℝ :=
  ((univ.filter fun i => a i ≠ b i).card : ℝ) / Fintype.card n

private theorem column_difference (a b : n) :
    (∑ j, ‖(if a = j then (1 : ℂ) else 0) - (if b = j then 1 else 0)‖ ^ 2) =
      if a = b then (0 : ℝ) else 2 := by
  by_cases h : a = b
  · subst b
    simp
  · rw [ite_eq_right h]
    have hEntry (j : n) : ‖(if a = j then (1 : ℂ) else 0) - (if b = j then 1 else 0)‖ ^ 2 =
        (if j = a then (1 : ℝ) else 0) + (if j = b then 1 else 0) := by
      by_cases ha : j = a
      · subst j
        simp [h, Ne.symm h]
      · by_cases hb : j = b
        · subst j
          simp [ha, Ne.symm ha]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    simp only [hEntry, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num

private theorem inverse_mismatch_count (a b : Equiv.Perm n) :
    (univ.filter (fun i => a⁻¹ i ≠ b⁻¹ i)).card = (univ.filter (fun i => a i ≠ b i)).card := by
  have he (i : n) : a⁻¹ (a i) = b⁻¹ (a i) ↔ a i = b i := by
    change a.symm (a i) = b.symm (a i) ↔ a i = b i
    rw [Equiv.symm_apply_apply]
    exact (Equiv.eq_symm_apply b).trans eq_comm
  calc
    _ = ∑ i, if a⁻¹ i ≠ b⁻¹ i then (1 : ℕ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    _ = ∑ i, if a i ≠ b i then (1 : ℕ) else 0 := by
      symm
      refine Fintype.sum_equiv a _ _ fun i => ?_
      change (if a i ≠ b i then (1 : ℕ) else 0) =
        if a⁻¹ (a i) ≠ b⁻¹ (a i) then 1 else 0
      exact ite_congr (propext (not_congr (he i)).symm) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl

theorem hs_perm_sq [Nonempty n] (a b : Equiv.Perm n) :
    hsDistance (permToUnitary a) (permToUnitary b) ^ 2 = 2 * hamming a b := by
  let M := a⁻¹.permMatrix ℂ - b⁻¹.permMatrix ℂ
  have hM (i j : n) : M i j =
      (if a⁻¹ i = j then (1 : ℂ) else 0) - (if b⁻¹ i = j then 1 else 0) := by
    simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      eq_comm]
  have hNorm : ‖M‖ ^ 2 =
      2 * ((univ.filter fun i => a i ≠ b i).card : ℝ) := by
    have hs : 0 ≤ ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    have he (i : n) :
        (if a⁻¹ i = b⁻¹ i then (0 : ℝ) else 2) = if a⁻¹ i ≠ b⁻¹ i then 2 else 0 := by
      by_cases h : a⁻¹ i = b⁻¹ i <;> simp [h]
    calc
      _ = (Real.sqrt (∑ i : n, ∑ j : n, ‖M i j‖ ^ 2)) ^ 2 := by
        rw [Matrix.frobenius_norm_def]
        simp only [Real.sqrt_eq_rpow, Real.rpow_two]
      _ = ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 := Real.sq_sqrt hs
      _ = _ := by
        simp only [hM, column_difference, he, ← sum_filter, sum_const, nsmul_eq_mul,
          inverse_mismatch_count, mul_comm]
  change (‖M‖ / Real.sqrt (Fintype.card n : ℝ)) ^ 2 = _
  rw [div_pow, Real.sq_sqrt (by positivity), hNorm, hamming]
  ring

theorem hs_perm_eq_sqrt [Nonempty n] (a b : Equiv.Perm n) :
    hsDistance (permToUnitary a) (permToUnitary b) = Real.sqrt (2 * hamming a b) := by
  rw [← hs_perm_sq, Real.sqrt_sq (TracialUnitaryQuotient.distance_nonneg _ _)]

variable {G I : Type} [Group G] (ω : Filter I) (d : I → ℕ)

/-- An arbitrary-index representative form of a Hamming approximation.
For an ultrafilter it is the usual metric-ultraproduct embedding data. -/
def HammingEmbedding (σ : G → (i : I) → Equiv.Perm (Fin (d i))) : Prop :=
  (∀ i, 0 < d i) ∧
  Tendsto (fun i => hamming (σ 1 i) 1) ω (𝓝 0) ∧
  (∀ a b, Tendsto (fun i => hamming (σ (a * b) i) (σ a i * σ b i)) ω (𝓝 0)) ∧
  ∀ g, g ≠ 1 → ¬ Tendsto (fun i => hamming (σ g i) 1) ω (𝓝 0)

theorem exists_injective_unitary_hom
    (σ : G → (i : I) → Equiv.Perm (Fin (d i))) (h : HammingEmbedding ω d σ) :
    ∃ φ : G →* TracialUnitaryQuotient.GroupQuotient ω d, Function.Injective φ := by
  obtain ⟨hd, h1, hMul, hSep⟩ := h
  let A (g : G) (i : I) := permToUnitary (σ g i)
  have bridge (a b : (i : I) → Equiv.Perm (Fin (d i))) :
      Tendsto (fun i => hamming (a i) (b i)) ω (𝓝 0) →
      Tendsto (fun i => hsDistance (permToUnitary (a i)) (permToUnitary (b i))) ω (𝓝 0) := by
    intro hh
    have he := (Real.continuous_sqrt.tendsto (2 * (0 : ℝ))).comp (tendsto_const_nhds.mul hh)
    simp only [mul_zero, Real.sqrt_zero] at he
    refine he.congr fun i => ?_
    let : Nonempty (Fin (d i)) := Fin.pos_iff_nonempty.mp (hd i)
    exact (hs_perm_eq_sqrt _ _).symm
  have hOne : Tendsto (fun i => hsDistance (A 1 i) 1) ω (𝓝 0) := by
    simpa only [A, map_one] using bridge (σ 1) (fun _ => 1) h1
  have hMul' (a b : G) :
      Tendsto (fun i => hsDistance (A (a * b) i) (A a i * A b i)) ω (𝓝 0) := by
    simpa only [A, map_mul] using bridge (σ (a * b)) (fun i => σ a i * σ b i) (hMul a b)
  let φ := TracialUnitaryQuotient.ofAsymptoticMul ω d A hOne hMul'
  refine ⟨φ, ?_⟩
  apply (injective_iff_map_eq_one φ).2
  intro g eg
  by_contra hn
  apply hSep g hn
  have hz := (TracialUnitaryQuotient.q_eq_one_iff ω d (A g)).mp eg
  have hz' : Tendsto (fun i => (1 / 2 : ℝ) * hsDistance (A g i) 1 ^ 2) ω (𝓝 0) := by
    simpa using (hz.pow 2).const_mul ((1 : ℝ) / 2)
  refine hz'.congr fun i => ?_
  let : Nonempty (Fin (d i)) := Fin.pos_iff_nonempty.mp (hd i)
  have hh := hs_perm_sq (σ g i) 1
  rw [map_one] at hh
  change (1 / 2 : ℝ) * hsDistance (permToUnitary (σ g i)) 1 ^ 2 = hamming (σ g i) 1
  rw [hh]
  ring

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSoficBridge
