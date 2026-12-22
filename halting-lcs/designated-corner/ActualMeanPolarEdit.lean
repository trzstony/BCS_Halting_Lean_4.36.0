import ActualMeanLocalControls
import Papers.LowTotalDegree.BCSHalting.BlockPolarDefect

set_option autoImplicit false

/-! Reverse ambient control on the actual rank algebra bounds the cost
of replacing the growing family by its direct-sum corner polar factors.
Random signs separate the blocks without paying their count. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Matrix Finset Cslib.BitString HaltingLCS.CenterWalk
open UniformWordProjections UniformWordMatrix EffectiveMatrixSOS
open SlofstraSixRows BlockPolarDefect CornerWordTransport PolarCornerBothSides BlockDiagonalContractions
open BlockDiagonalEnergy
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder Classical

noncomputable section

variable {I Y S : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype Y] [Fintype S] [Nonempty S]
local notation "M₀" => Matrix I I ℂ

omit [Nonempty I] [Nonempty S] in
theorem mean_signed_energy (q : Y → M₀) (U : S → unitary M₀) :
    (𝔼 σ : Y → Bool, meanEnergy U (weighted q (fun y => signVal (σ y)))) =
      𝔼 s : S, ∑ y, ‖derivative (U s : M₀) (q y)‖ ^ 2 := by
  have he (s : S) (σ : Y → Bool) :
      rootEnergy (U s) (weighted q (fun y => signVal (σ y))) =
        ‖derivative (U s : M₀) (weighted q (fun y => signVal (σ y)))‖ ^ 2 := by
    rw [norm_derivative]
    rfl
  unfold meanEnergy
  simp only [he]
  rw [Finset.expect_comm]
  congr 1
  funext s
  unfold weighted
  simp_rw [map_sum, map_smul]
  exact expect_norm_sum_signVal_smul_sq (fun y => derivative (U s : M₀) (q y))

omit [Nonempty I] in
theorem actual_mean_polar_edit {q : Y → M₀} (hq : Partition q)
    (U : S → unitary M₀) (β : ℝ)
    (hSigned : ∀ σ : Y → Bool, meanEnergy U (weighted q (fun y => signVal (σ y))) ≤ β) :
    ∃ (v : ∀ _s : S, ∀ y, CornerUnitary (q y)) (V : S → unitary M₀),
      (∀ s, (V s : M₀) = ∑ y, (v s y).val) ∧
      (∀ s y, ‖(U s : M₀) * q y - (v s y).val‖ ^ 2 ≤
        ‖(U s : M₀) * q y - q y * (U s : M₀)‖ ^ 2) ∧
      (𝔼 s : S, ∑ y, ‖derivative (U s : M₀) (q y)‖ ^ 2) ≤ β ∧
      editMeanCost U V ≤ 8 * Real.sqrt β := by
  have he (s : S) (y : Y) := exists_both_errors (U s) (q y)
    (hq.pos y).isHermitian (hq.idem y)
  choose v hv _ using he
  let V (s : S) : unitary M₀ := ⟨_, assembled_unitary hq (v s)⟩
  have hE (s : S) : hsDistance (U s) (V s) ^ 2 ≤ ∑ y, ‖derivative (U s : M₀) (q y)‖ ^ 2 := by
    rw [hsDistance, div_pow]
    change ‖(U s : M₀) - ∑ y, (v s y).val‖ ^ 2 / _ ≤ _
    rw [block_polar_error_sq (U s) hq (v s)]
    simp_rw [norm_derivative, div_pow, Finset.sum_div]
    exact sum_le_sum fun y _ => div_le_div_of_nonneg_right (hv s y) (sq_nonneg _)
  have hMean : (𝔼 s : S, ∑ y, ‖derivative (U s : M₀) (q y)‖ ^ 2) ≤ β := by
    rw [← mean_signed_energy q U]
    simpa only [Fintype.expect_const] using Finset.expect_le_expect
      (s := (Finset.univ : Finset (Y → Bool))) (fun σ _ => hSigned σ)
  refine ⟨v,V,fun _ => rfl,hv,hMean,?_⟩
  have hb : (𝔼 s : S, (hsDistance (U s) (V s)) ^ 2) ≤ β :=
    (Finset.expect_le_expect (s := (Finset.univ : Finset S)) (fun s _ => hE s)).trans hMean
  let a (s : S) := hsDistance (U s) (V s)
  let m := 𝔼 s, a s
  have hM : 0 ≤ m := Finset.expect_nonneg fun s _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hVar : 0 ≤ 𝔼 s, (a s - m) ^ 2 := Finset.expect_nonneg fun s _ => sq_nonneg _
  have he : (𝔼 s, (a s - m) ^ 2) = (𝔼 s, a s ^ 2) - m ^ 2 := by
    have hpt (s : S) : (a s - m) ^ 2 = a s ^ 2 - (2 * m) * a s + m ^ 2 := by ring
    simp only [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Fintype.expect_const]
    change (𝔼 s, a s ^ 2) - (2 * m) * m + m ^ 2 = _
    ring
  rw [he] at hVar
  have hSq : m ^ 2 ≤ β := by
    exact (sub_nonneg.mp hVar).trans hb
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hSq) (by norm_num)

end
end HaltingLCS.ActualSelectedBlock
