module

public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionComplex
public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingSequence
import Mathlib.Tactic

/-! Exact weighted mean of relative boundaries and scalarity on
selected held blocks, including every bounded complex representative. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Finset Filter WeightedAlmostErgodic WeightedPartitionVarianceSum HeldRestrictedKernel
open WeightedPartitionFixed WeightedCutBoundary WeightedCutGlobal WeightedCutIteration
open scoped BigOperators Topology

section Relative

variable {X J : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (J i)]

omit [(i : ℕ) → Fintype (J i)] in
theorem boundary_le_block_mass (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (hW : Reversible μ w) (l : ∀ i, X i → J i) (i : ℕ) (j : J i) :
    boundary (w i) (bits (l i) j) ≤ cutMass (μ i) (bits (l i) j) := by
  classical
  have he : cutBits (fiber (l i) j) = bits (l i) j := by
    funext x
    simp [cutBits, fiber, bits]
  calc
    _ = boundary (w i) (cutBits (fiber (l i) j)) := congrArg (boundary (w i)) he.symm
    _ ≤ _ := WeightedSmoothingSequence.boundary_le_mass (w i) (μ i)
      (hW.edge_nonneg i) (hW.row_sum i) (fiber (l i) j)
    _ = _ := (cutMass_bits (μ i) (l i) j).symm

/-- Weighted mean treats the zero-mass exceptional label correctly:
its boundary is also zero, so the identity has no positivity side condition. -/
theorem weighted_relative_boundary_eq (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (hW : Reversible μ w) (l : ∀ i, X i → J i) (i : ℕ) :
    (∑ j, cutMass (μ i) (bits (l i) j) *
      (boundary (w i) (bits (l i) j) / cutMass (μ i) (bits (l i) j))) = boundarySum w l i := by
  unfold boundarySum
  refine sum_congr rfl fun j _ => ?_
  by_cases h : cutMass (μ i) (bits (l i) j) = 0
  · have hn : 0 ≤ boundary (w i) (bits (l i) j) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => ite_nonneg (hW.edge_nonneg i x y) le_rfl
    have hz := le_antisymm ((boundary_le_block_mass μ w hW l i j).trans_eq h) hn
    rw [h, hz, zero_mul]
  · field_simp

theorem tendsto_weighted_relative_boundary
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (hW : Reversible μ w) (l : ∀ i, X i → J i) (F : Filter ℕ)
    (hBd : Tendsto (boundarySum w l) F (𝓝 0)) :
    Tendsto (fun i => ∑ j, cutMass (μ i) (bits (l i) j) *
      (boundary (w i) (bits (l i) j) / cutMass (μ i) (bits (l i) j))) F (𝓝 0) :=
  hBd.congr' (Eventually.of_forall fun i => (weighted_relative_boundary_eq μ w hW l i).symm)

end Relative

section Held

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def conditionalMass (μ : ∀ i, X i → ℝ) (B : ∀ i, X i → Bool) (i : ℕ) : X i → ℝ :=
  restrMass (μ i) (B i)

def conditionalWeight (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (B : ∀ i, X i → Bool) (i : ℕ) : X i → X i → ℝ :=
  heldWeight (μ i) (w i) (B i)

theorem conditionalReversible
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i)) :
    Reversible (conditionalMass μ B) (conditionalWeight μ w B) where
  mass_nonneg i := restrMass_nonneg (μ i) (B i) (hW.mass_nonneg i) (hB i)
  edge_nonneg i := heldWeight_nonneg (μ i) (w i) (B i) (hW.edge_nonneg i) (hB i)
  symmetric i := heldWeight_symm (μ i) (w i) (B i) (hW.symmetric i)
  row_sum i := heldWeight_rows (μ i) (w i) (B i) (hW.row_sum i)

omit [(i : ℕ) → DecidableEq (X i)] in
def scalarSeq (z : ℂ) : BoundedSeq X := ⟨fun _ _ => z, ⟨‖z‖, fun _ _ => le_rfl⟩⟩

omit [(i : ℕ) → DecidableEq (X i)] in
theorem scalar_massSq (μ : ∀ i, X i → ℝ) (hSum : ∀ i, ∑ x, μ i x = 1)
    (i : ℕ) (z : ℂ) : massSq (μ i) (fun _ => z) = ‖z‖ ^ 2 := by
  rw [massSq, ← sum_mul, hSum, one_mul]

set_option maxHeartbeats 650000 in
-- The proof simultaneously handles the real and imaginary conditional means and the trace limit.
/-- For a selected sequence of expanding blocks, a bounded complex test of
unit radius and vanishing held energy is almost surely a scalar class. -/
theorem held_scalar_unit
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (ω : Ultrafilter ℕ) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i (s : X i → Bool), (∀ x, s x = true → B i x = true) →
      0 < cutMass (μ i) s → cutMass (μ i) s ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) s ≤ boundary (w i) s)
    (hOut : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0))
    (f : BoundedSeq X) (hf : ∀ i x, ‖f.val i x‖ ≤ 1)
    (hE : EnergyNull (conditionalWeight μ w B) ω f) :
    ∃ z : ℂ, L2Null (conditionalMass μ B) ω (f - scalarSeq z) := by
  let ν := conditionalMass μ B
  let W := conditionalWeight μ w B
  have hV := conditionalReversible μ w hW B hB
  have hSum (i : ℕ) : ∑ x, ν i x = 1 := restrMass_sum (μ i) (B i) (hB i)
  have hComp (p : ℂ →ₗ[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) :
      Tendsto (fun i => variance (ν i) (fun x => p (f.val i x))) ω (𝓝 0) := by
    apply tendsto_held_variance ω μ w B hW.mass_nonneg hW.edge_nonneg hW.symmetric
      hW.row_sum hB hc (fun i x => p (f.val i x)) (fun i x => (hp _).trans (hf i x)) hExp _ hOut
    exact tendsto_const_nhds.squeeze hE
      (fun i => WeightedCoareaEnergy.energy_nonneg _ _ (hV.edge_nonneg i))
      (fun i => energy_component_le (W i) (f.val i) p hp (hV.edge_nonneg i))
  let a (i : ℕ) := traceSequence ν f i
  have hA (i : ℕ) : ‖a i‖ ≤ 1 := by
    refine (weightedTrace_norm_le _ _ (hV.mass_nonneg i) (hSum i)).trans ?_
    apply (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
    calc
      massSq (ν i) (f.val i) ≤ ∑ x, ν i x * 1 := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hV.mass_nonneg i x)
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf i x) 2
      _ = 1 := by simp only [mul_one, hSum]
  have hRe (i : ℕ) : (a i).re = ∑ x, ν i x * (f.val i x).re := by
    simp [a, traceSequence, weightedTrace, Complex.re_sum, Complex.mul_re]
  have hIm (i : ℕ) : (a i).im = ∑ x, ν i x * (f.val i x).im := by
    simp [a, traceSequence, weightedTrace, Complex.im_sum, Complex.mul_im]
  let g : BoundedSeq X := ⟨fun i _ => a i, ⟨1, fun i _ => hA i⟩⟩
  have hfg : L2Null ν ω (f - g) := by
    have h := (hComp Complex.reLm Complex.abs_re_le_norm).add
      (hComp Complex.imLm Complex.abs_im_le_norm)
    rw [add_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun i => ?_
    change _ = massSq (ν i) (fun x => f.val i x - a i)
    have hm := massSq_re_im (ν i) (f.val i) (fun _ => (a i).re) (fun _ => (a i).im)
    change massSq (ν i) (fun x => f.val i x - a i) = _ at hm
    rw [hRe, hIm] at hm
    exact hm.symm
  let z := seqTrace ν ω f
  have ha : Tendsto a ω (𝓝 z) := tendsto_seqTrace ν hV.mass_nonneg hSum ω f
  have hgz : L2Null ν ω (g - scalarSeq z) := by
    have hl := ((ha.sub (tendsto_const_nhds (x := z))).norm).pow 2
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hl
    exact hl.congr' (Eventually.of_forall fun i => (scalar_massSq ν hSum i (a i - z)).symm)
  have hn := null_add hV.mass_nonneg hfg hgz
  have he : (f - g) + (g - scalarSeq z) = f - scalarSeq z := by abel
  exact ⟨z, he ▸ hn⟩

theorem held_scalar
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (ω : Ultrafilter ℕ) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i (s : X i → Bool), (∀ x, s x = true → B i x = true) →
      0 < cutMass (μ i) s → cutMass (μ i) s ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) s ≤ boundary (w i) s)
    (hOut : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0))
    (f : BoundedSeq X) (hE : EnergyNull (conditionalWeight μ w B) ω f) :
    ∃ z : ℂ, L2Null (conditionalMass μ B) ω (f - scalarSeq z) := by
  obtain ⟨K, hK⟩ := f.property
  let C := max K 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let z : ℂ := (C : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  let f' : BoundedSeq X := z⁻¹ • f
  have hf' (i : ℕ) (x : X i) : ‖f'.val i x‖ ≤ 1 := by
    change ‖z⁻¹ * f.val i x‖ ≤ 1
    rw [norm_mul, norm_inv, show ‖z‖ = C by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]]
    exact (inv_mul_le_one₀ hC).2 ((hK i x).trans (le_max_left _ _))
  have hE' : EnergyNull (conditionalWeight μ w B) ω f' := by
    have h := hE.const_mul (‖z⁻¹‖ ^ 2)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun i =>
      (dirichletSq_smul (conditionalWeight μ w B i) (f.val i) z⁻¹).symm)
  obtain ⟨a, ha⟩ := held_scalar_unit μ w hW B hB ω c hc hExp hOut f' hf' hE'
  refine ⟨z * a, ?_⟩
  have heq : z • (f' - scalarSeq a) = f - scalarSeq (z * a) := by
    rw [smul_sub, ← mul_smul, mul_inv_cancel₀ hz, one_smul]
    rfl
  rw [← heq]
  have h := ha.const_mul (‖z‖ ^ 2)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun i =>
    (massSq_smul (conditionalMass μ B i) ((f' - scalarSeq a).val i) z).symm)

/-- The invariant algebra of the held conditional trace has only scalar
elements. Coordinates outside the selected block have zero conditional mass. -/
theorem held_invariantAlgebra_eq_scalars
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (B : ∀ i, X i → Bool) (hB : ∀ i, 0 < cutMass (μ i) (B i))
    (ω : Ultrafilter ℕ) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i (s : X i → Bool), (∀ x, s x = true → B i x = true) →
      0 < cutMass (μ i) s → cutMass (μ i) s ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) s ≤ boundary (w i) s)
    (hOut : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0)) :
    (↑(invariantAlgebra _ _ (conditionalReversible μ w hW B hB) ω) : Set _) =
      Set.range (fun z : ℂ => mkClass _ (conditionalReversible μ w hW B hB).mass_nonneg ω
        (scalarSeq z)) := by
  let ν := conditionalMass μ B
  let W := conditionalWeight μ w B
  let hV := conditionalReversible μ w hW B hB
  ext q
  constructor
  · intro hq
    change q ∈ invariantAlgebra ν W hV ω at hq
    rw [invariantAlgebra, StarSubalgebra.mem_map] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    obtain ⟨z, h0⟩ := held_scalar μ w hW B hB ω c hc hExp hOut f hf
    exact ⟨z, ((mkClass_eq_iff ν hV.mass_nonneg ω _ _).2 h0).symm⟩
  · rintro ⟨z, rfl⟩
    exact (mem_invariantAlgebra_iff ν W hV ω (scalarSeq z)).2 (by
      change Tendsto (fun i => dirichletSq (W i) (fun _ => z)) ω (𝓝 0)
      simp only [dirichletSq_const]
      exact tendsto_const_nhds)

end Held

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
