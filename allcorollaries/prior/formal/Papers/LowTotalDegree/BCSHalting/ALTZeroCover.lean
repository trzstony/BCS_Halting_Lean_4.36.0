module

public import Papers.LowTotalDegree.BCSHalting.ALTTheorem35
import Mathlib.Tactic

/-! The exact zero-energy case of ALT Proposition 3.5 from compactness in
the original finite-dimensional matrix space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTZeroCover

open Matrix Round Filter ALTTraceCoverage ALTNormalizedCoarea ALTTheorem34 ALTTheorem35
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder Topology

variable {h j l : Type} [Fintype h] [DecidableEq h] [Fintype j] [Fintype l]

local notation "H" => Matrix h h ℂ

theorem partial_norm_le (X : H) (hX : IsProj (Xᴴ * X)) :
    ‖X‖ ≤ √(Fintype.card h : ℝ) := by
  have ht := (Complex.nonneg_iff.mp hX.one_sub.posSemidef.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re] at ht
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [square_rectangle_trace, Real.sq_sqrt (by positivity)]
  exact sub_nonneg.mp ht

theorem continuous_energy (U : l → unitary H) : Continuous (normalizedEnergy U) := by
  unfold normalizedEnergy ALTMatrixCoarea.energy
  fun_prop

omit [DecidableEq h] in
theorem continuous_normalizedTrace : Continuous (normalizedTrace : H → ℝ) := by
  unfold normalizedTrace
  exact (Complex.continuous_re.comp continuous_id.matrix_trace).div_const _

omit [DecidableEq h] in
theorem proj_limit {ι : Type} {f : Filter ι} [f.NeBot] {X : ι → H} {P : H}
    (hT : Tendsto X f (𝓝 P)) (hP : ∀ i, IsProj (X i)) : IsProj P :=
  ⟨tendsto_nhds_unique (hT.star.congr (fun i => (hP i).1)) hT,
    tendsto_nhds_unique ((hT.mul hT).congr (fun i => (hP i).2)) hT⟩

theorem correct_zero [Nonempty h] [Nonempty l]
    (U : l → unitary H) (q : j → H) (hq : ∀ i, IsProj (q i))
    (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3)
    (hEnergy : (∑ i, normalizedEnergy U (q i)) ≤ 0)
    (hQ : (∑ i, q i).PosSemidef) :
    ∃ X : j → H,
      (∀ i, IsProj ((X i)ᴴ * X i) ∧ IsProj (X i * (X i)ᴴ) ∧ X i * (X i)ᴴ ≤ q i) ∧
      (∀ i l, i ≠ l → ((X i)ᴴ * X i) * ((X l)ᴴ * X l) = 0) ∧
      (∑ i, normalizedEnergy U (X i)) = 0 ∧
      (∑ i, normalizedEnergy U ((X i)ᴴ * X i)) = 0 ∧
      normalizedTrace (1 - ∑ i, (X i)ᴴ * X i) ≤ deficit hQ / Fintype.card h := by
  classical
  let _ : ProperSpace H := FiniteDimensional.proper ℂ _
  let L (n : ℕ) : ℝ := 32 + n
  have hL (n : ℕ) : 32 ≤ L n := le_add_of_nonneg_right (by positivity)
  have hEn (n : ℕ) : (∑ i, normalizedEnergy U (q i)) ≤ Real.exp (-L n) :=
    hEnergy.trans (Real.exp_nonneg _)
  choose V hProj hOrth hVE hPE hCov using
    fun n => correct_small_cover U q hq hTrace (L n) (hL n) (hEn n) hQ
  let R : ℝ := √(Fintype.card h : ℝ)
  have hMem (n : ℕ) : V n ∈ Metric.closedBall (0 : j → H) R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => partial_norm_le (V n i) (hProj n i).1
  obtain ⟨X, _, ψ, hψ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hMem
  have hLinf : Tendsto L atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hRates (c : ℝ) : Tendsto (fun n => c / √(L (ψ n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hLinf.comp hψ.tendsto_atTop))
  have hOne (i : j) : Tendsto (fun n => V (ψ n) i) atTop (𝓝 (X i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  have hSrc (i : j) :
      Tendsto (fun n => (V (ψ n) i)ᴴ * V (ψ n) i) atTop (𝓝 ((X i)ᴴ * X i)) :=
    (hOne i).star.mul (hOne i)
  have hTgt (i : j) :
      Tendsto (fun n => V (ψ n) i * (V (ψ n) i)ᴴ) atTop (𝓝 (X i * (X i)ᴴ)) :=
    (hOne i).mul (hOne i).star
  have hTraceLim : Tendsto (fun n => normalizedTrace (1 - ∑ i, (V (ψ n) i)ᴴ * V (ψ n) i))
      atTop (𝓝 (normalizedTrace (1 - ∑ i, (X i)ᴴ * X i))) :=
    continuous_normalizedTrace.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => hSrc i))
  have hENonneg (A : H) : 0 ≤ normalizedEnergy U A := by
    unfold normalizedEnergy ALTMatrixCoarea.energy denom
    positivity
  refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨proj_limit (hSrc i) (fun n => (hProj (ψ n) i).1),
      proj_limit (hTgt i) (fun n => (hProj (ψ n) i).2.1),
      le_of_tendsto_of_tendsto' (hTgt i) tendsto_const_nhds (fun n => (hProj (ψ n) i).2.2)⟩
  · intro i k hn
    exact tendsto_nhds_unique ((hSrc i).mul (hSrc k))
      (tendsto_const_nhds.congr (fun n => (hOrth (ψ n) i k hn).symm))
  · exact le_antisymm (le_of_tendsto_of_tendsto'
      (tendsto_finsetSum _ fun i _ => (continuous_energy U).continuousAt.tendsto.comp (hOne i))
      (hRates 300) (fun n => hVE (ψ n))) (Finset.sum_nonneg fun i _ => hENonneg (X i))
  · exact le_antisymm (le_of_tendsto_of_tendsto'
      (tendsto_finsetSum _ fun i _ => (continuous_energy U).continuousAt.tendsto.comp (hSrc i))
      (hRates 1200) (fun n => hPE (ψ n))) (Finset.sum_nonneg fun i _ => hENonneg ((X i)ᴴ * X i))
  · apply le_of_tendsto_of_tendsto' hTraceLim _ (fun n => hCov (ψ n))
    simpa only [add_zero] using tendsto_const_nhds.add (hRates 8)

end Papers.LowTotalDegree.BCSHalting.ALTZeroCover
