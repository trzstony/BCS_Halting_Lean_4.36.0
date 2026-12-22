module

public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionVarianceSum
public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantWalk
import Mathlib.Tactic

/-! All bounded complex fixed functions, not just signs, have literal
block-constant representatives in the actual weighted quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Finset Filter WeightedAlmostErgodic WeightedPartitionVarianceSum
open WeightedPartitionFixed WeightedCutBoundary WeightedCutGlobal WeightedCutIteration
open scoped BigOperators Topology

section Finite

variable {Y L : Type} [Fintype Y] [Fintype L] [DecidableEq L]

theorem energy_component_le (w : Y → Y → ℝ) (f : Y → ℂ) (p : ℂ →ₗ[ℝ] ℝ)
    (hp : ∀ z, |p z| ≤ ‖z‖) (hw : ∀ x y, 0 ≤ w x y) :
    WeightedCoareaEnergy.energy w (fun x => p (f x)) ≤ dirichletSq w f := by
  unfold WeightedCoareaEnergy.energy dirichletSq
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hw x y)
  rw [← p.map_sub]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp (f x - f y)) 2

omit [Fintype L] [DecidableEq L] in
theorem massSq_re_im (μ : Y → ℝ) (f : Y → ℂ) (a b : Y → ℝ) :
    massSq μ (fun x => f x - ⟨a x, b x⟩) =
      (∑ x, μ x * ((f x).re - a x) ^ 2) + ∑ x, μ x * ((f x).im - b x) ^ 2 := by
  simp only [massSq, ← sum_add_distrib, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  exact sum_congr rfl fun x _ => by ring

theorem blockConstant_dirichlet (w : Y → Y → ℝ) (l : Y → L) (f : Y → ℂ)
    (hw : ∀ x y, 0 ≤ w x y) (K : ℝ) (hf : ∀ x, ‖f x‖ ≤ K)
    (hBlock : ∀ x y, l x = l y → f x = f y) :
    dirichletSq w f ≤ 2 * K ^ 2 * ∑ j, boundary w (bits l j) := by
  unfold dirichletSq
  rw [show (∑ j, boundary w (bits l j)) =
      ∑ x, ∑ y, if l x ≠ l y then w x y else 0 from sum_boundaries_eq w l]
  have hh (x y : Y) : w x y * ‖f x - f y‖ ^ 2 ≤
      (4 * K ^ 2) * (if l x ≠ l y then w x y else 0) := by
    by_cases h : l x = l y
    · simp [h, hBlock x y h]
    · rw [ite_eq_left h, mul_comm (4 * K ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (hw x y)
      have hd : ‖f x - f y‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [hf x, hf y])
      exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by ring)
  have h : (∑ x, ∑ y, w x y * ‖f x - f y‖ ^ 2) ≤
      ∑ x, ∑ y, (4 * K ^ 2) * (if l x ≠ l y then w x y else 0) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => hh x y
  simp only [← mul_sum] at h
  linarith only [h]

theorem approximate_complex_by_means [DecidableEq Y]
    (μ : Y → ℝ) (w : Y → Y → ℝ) (l : Y → L) (e : L)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hr : ∀ x, ∑ y, w x y = μ x)
    (c : ℝ) (hc : 0 < c)
    (hExp : ∀ j ≠ e, Expands μ (fun A => boundary w (cutBits A)) c (fiber l j))
    (f : Y → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ a : L → ℂ, (∀ j, ‖a j‖ ≤ 2) ∧
      massSq μ (fun x => f x - a (l x)) ≤
        2 * cutMass μ (bits l e) +
          (2 * Real.sqrt (2 * dirichletSq w f) + 8 * ∑ j, boundary w (bits l j)) / c := by
  obtain ⟨a, ha, hA⟩ := approximate_by_means μ w l e hμ h1 hw hs hr c hc hExp
    (fun x => (f x).re) (fun x => (Complex.abs_re_le_norm _).trans (hf x))
  obtain ⟨b, hb, hB⟩ := approximate_by_means μ w l e hμ h1 hw hs hr c hc hExp
    (fun x => (f x).im) (fun x => (Complex.abs_im_le_norm _).trans (hf x))
  refine ⟨fun j => ⟨a j, b j⟩, fun j => (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (ha j) (hb j)).trans_eq (by norm_num)), ?_⟩
  change massSq μ (fun x => f x - Complex.mk (a (l x)) (b (l x))) ≤ _
  rw [massSq_re_im μ f (fun x => a (l x)) (fun x => b (l x))]
  have hRe := energy_component_le w f Complex.reLm Complex.abs_re_le_norm hw
  have hIm := energy_component_le w f Complex.imLm Complex.abs_im_le_norm hw
  have hRe' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hRe (by norm_num : (0 : ℝ) ≤ 2))
  have hIm' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hIm (by norm_num : (0 : ℝ) ≤ 2))
  change Real.sqrt (2 * WeightedCoareaEnergy.energy w (fun x => (f x).re)) ≤
    Real.sqrt (2 * dirichletSq w f) at hRe'
  change Real.sqrt (2 * WeightedCoareaEnergy.energy w (fun x => (f x).im)) ≤
    Real.sqrt (2 * dirichletSq w f) at hIm'
  calc
    _ ≤ _ := add_le_add
      (hA.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hRe' le_rfl) hc.le)))
      (hB.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hIm' le_rfl) hc.le)))
    _ = _ := by ring

end Finite

section Sequence

variable {X J : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (J i)]

def BlockConstant (l : ∀ i, X i → J i) (f : BoundedSeq X) : Prop :=
  ∀ i x y, l i x = l i y → f.val i x = f.val i y

/-- Literal block-constant bounded sequences, before dividing out the weighted
trace-null ideal. -/
def blockSeqs (l : ∀ i, X i → J i) : StarSubalgebra ℂ (BoundedSeq X) where
  carrier := {f | BlockConstant l f}
  zero_mem' := fun _ _ _ _ => rfl
  one_mem' := fun _ _ _ _ => rfl
  add_mem' hf hg := fun i x y h => congrArg₂ (· + ·) (hf i x y h) (hg i x y h)
  mul_mem' hf hg := fun i x y h => congrArg₂ (· * ·) (hf i x y h) (hg i x y h)
  algebraMap_mem' _ := fun _ _ _ _ => rfl
  star_mem' hf := fun i x y h => congrArg star (hf i x y h)

/-- The image of the tracial product of the block-constant coordinate algebras. -/
def blockAlgebra (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (F : Filter ℕ)
    (l : ∀ i, X i → J i) : StarSubalgebra ℂ (Quot μ hμ F) :=
  (blockSeqs l).map (starMk μ hμ F)

def boundarySum (w : ∀ i, X i → X i → ℝ) (l : ∀ i, X i → J i) (i : ℕ) : ℝ :=
  ∑ j, boundary (w i) (bits (l i) j)

theorem blockConstant_energyNull (w : ∀ i, X i → X i → ℝ) (F : Filter ℕ)
    (l : ∀ i, X i → J i) (hw : ∀ i x y, 0 ≤ w i x y)
    (hBd : Tendsto (boundarySum w l) F (𝓝 0)) (f : BoundedSeq X) (hf : BlockConstant l f) :
    EnergyNull w F f := by
  obtain ⟨K, hK⟩ := f.property
  have h := hBd.const_mul (2 * K ^ 2)
  rw [mul_zero] at h
  exact tendsto_const_nhds.squeeze h (fun i => dirichletSq_nonneg _ _ (hw i))
    (fun i => blockConstant_dirichlet _ _ _ (hw i) K (hK i) (hf i))

variable [∀ i, DecidableEq (X i)]

theorem exists_block_representative_unit
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hSum : ∀ i, ∑ x, μ i x = 1) (F : Filter ℕ)
    (l : ∀ i, X i → J i) (e : ∀ i, J i) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i j, j ≠ e i →
      Expands (μ i) (fun A => boundary (w i) (cutBits A)) c (fiber (l i) j))
    (hEx : Tendsto (fun i => cutMass (μ i) (bits (l i) (e i))) F (𝓝 0))
    (hBd : Tendsto (boundarySum w l) F (𝓝 0))
    (f : BoundedSeq X) (hf : ∀ i x, ‖f.val i x‖ ≤ 1) (hE : EnergyNull w F f) :
    ∃ g : BoundedSeq X, BlockConstant l g ∧ L2Null μ F (f - g) := by
  choose a hA hDist using fun i =>
    approximate_complex_by_means (μ i) (w i) (l i) (e i) (hW.mass_nonneg i)
      (hSum i) (hW.edge_nonneg i) (hW.symmetric i) (hW.row_sum i) c hc (hExp i) (f.val i) (hf i)
  let g : BoundedSeq X := ⟨fun i x => a i (l i x), ⟨2, fun i x => hA i (l i x)⟩⟩
  refine ⟨g, fun i x y h => congrArg (a i) h, ?_⟩
  have hUp := (hEx.const_mul 2).add
    ((((hE.const_mul 2).sqrt.const_mul 2).add (hBd.const_mul 8)).div_const c)
  simp only [mul_zero, Real.sqrt_zero, add_zero, zero_div] at hUp
  exact tendsto_const_nhds.squeeze hUp
    (fun i => massSq_nonneg (μ i) ((f - g).val i) (hW.mass_nonneg i)) hDist

theorem exists_block_representative
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hSum : ∀ i, ∑ x, μ i x = 1) (F : Filter ℕ)
    (l : ∀ i, X i → J i) (e : ∀ i, J i) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i j, j ≠ e i →
      Expands (μ i) (fun A => boundary (w i) (cutBits A)) c (fiber (l i) j))
    (hEx : Tendsto (fun i => cutMass (μ i) (bits (l i) (e i))) F (𝓝 0))
    (hBd : Tendsto (boundarySum w l) F (𝓝 0))
    (f : BoundedSeq X) (hE : EnergyNull w F f) :
    ∃ g : BoundedSeq X, BlockConstant l g ∧ L2Null μ F (f - g) := by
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
  have hE' : EnergyNull w F f' := by
    have h := hE.const_mul (‖z⁻¹‖ ^ 2)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun i => (dirichletSq_smul (w i) (f.val i) z⁻¹).symm)
  obtain ⟨g', hg', hn'⟩ :=
    exists_block_representative_unit μ w hW hSum F l e c hc hExp hEx hBd f' hf' hE'
  refine ⟨z • g', fun i x y he => congrArg (z * ·) (hg' i x y he), ?_⟩
  have heq : z • (f' - g') = f - z • g' := by
    rw [smul_sub, ← mul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [← heq]
  have h := hn'.const_mul (‖z‖ ^ 2)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun i => (massSq_smul (μ i) ((f' - g').val i) z).symm)

/-- Exact algebra identification, using every bounded complex
representative and no generation-by-projections hypothesis. -/
theorem invariantAlgebra_eq_blockAlgebra
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hSum : ∀ i, ∑ x, μ i x = 1) (F : Filter ℕ)
    (l : ∀ i, X i → J i) (e : ∀ i, J i) (c : ℝ) (hc : 0 < c)
    (hExp : ∀ i j, j ≠ e i →
      Expands (μ i) (fun A => boundary (w i) (cutBits A)) c (fiber (l i) j))
    (hEx : Tendsto (fun i => cutMass (μ i) (bits (l i) (e i))) F (𝓝 0))
    (hBd : Tendsto (boundarySum w l) F (𝓝 0)) :
    invariantAlgebra μ w hW F = blockAlgebra μ hW.mass_nonneg F l := by
  apply le_antisymm
  · intro q hq
    rw [invariantAlgebra, StarSubalgebra.mem_map] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    have hfE : EnergyNull w F f := hf
    obtain ⟨g, hg, hn⟩ :=
      exists_block_representative μ w hW hSum F l e c hc hExp hEx hBd f hfE
    rw [blockAlgebra, StarSubalgebra.mem_map]
    exact ⟨g, hg, ((mkClass_eq_iff μ hW.mass_nonneg F _ _).2 hn).symm⟩
  · intro q hq
    rw [blockAlgebra, StarSubalgebra.mem_map] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    exact (mem_invariantAlgebra_iff μ w hW F f).2
      (blockConstant_energyNull w F l hW.edge_nonneg hBd f hf)

end Sequence

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
