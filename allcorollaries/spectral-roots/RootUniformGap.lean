import ShearTailLimit
import FiniteShearMassClosure
import SteinbergSpectralEndpoints
import Mathlib.Tactic

/-! Halting-LCS §6.1: the literal 18ε and 144qε estimates, for the
presented Steinberg group and every root-generated image. The proof
runs entirely on finite cylinder Hilbert laws followed by strong
convergence of orthogonal projections. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.RootUniformGap

open WordCutoff RootShearCutoffs LinearShearDegrees FiniteColumnSpectrum
open FiniteShearModel RelativeShearLaw ShearTailLimit
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection Filter
open scoped HaltingLCS.SpectralRoots.FiniteColumnSpectrum Topology

set_option linter.unusedSectionVars false

variable {I A G : Type} [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [Group G] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)
variable (i k j : I) (hi : i ≠ j) (hk : k ≠ j) (hik : i ≠ k)
variable (D : Submodule (ZMod 2) A)

local instance cutoffFintype [Fintype D] (n : ℕ) : Fintype (level D n) := Fintype.ofFinite _

theorem relative_ninth [Fintype D] (h₁ : (1 : A) ∈ D) (v : H)
    (hvUnit : ‖v‖ = 1)
    (hvOrtho : v ∈ (fixed U (translationRootGroup (G := G) i k j hi hk D))ᗮ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hMove : ∀ g ∈ tests (G := G) i k j hi hk hik D, ‖U g v - v‖ ≤ δ) :
    (1/9 : ℝ) ≤ δ := by
  have hS (o : Bool) (a : D) : ‖U (shearRoot i k hik o a.val) v - v‖ ≤ δ :=
    hMove _ (Or.inl ⟨(o,a),rfl⟩)
  have hFirst : ‖U (RootSystem.root i j hi (1 : A)) v - v‖ ≤ δ :=
    hMove _ (Or.inr (Or.inl rfl))
  have hSecond : ‖U (RootSystem.root k j hk (1 : A)) v - v‖ ≤ δ :=
    hMove _ (Or.inr (Or.inr rfl))
  have hb (n : ℕ) :
      1 ≤ 7 * (δ^2 / 2) + 8*δ +
      mass (large U i k j hi hk D n) v {l | pairLevel D n (fullPair D n l) = n+1} := by
    apply FiniteShearMassClosure.budget _ D n (fullPair D n) v hvUnit δ
    · intro o a
      exact score_le U i k j hi hk D hik n o a v hvUnit δ (hS o a)
    · intro o
      exact tie_push_le U i k j hi hk D hik n o ⟨1,h₁⟩ v hvUnit δ (hS o ⟨1,h₁⟩)
    · exact zero_mass_le U i k j hi hk D n v δ hδ hFirst hSecond
  have hf := tail_to_zero U i k j hi hk D v hvOrtho
  have hLim := (tendsto_const_nhds (f := atTop) (x := 7*(δ^2/2)+8*δ)).add hf
  have h : 1 ≤ 7*(δ^2 / 2) + 8*δ := by
    simpa only [add_zero] using ge_of_tendsto' hLim hb
  by_contra! hn
  have hsq : δ^2 ≤ δ/9 := by
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hn.le)]
  linarith only [h,hsq,hn]

theorem translation_eighteen [Fintype D] (h₁ : (1 : A) ∈ D) (v : H)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ g ∈ tests (G := G) i k j hi hk hik D, ‖U g v - v‖ ≤ ε)
    (g : G) (hg : g ∈ translationRootGroup (G := G) i k j hi hk D) :
    ‖U g v - v‖ ≤ 18*ε := by
  let N := translationRootGroup (G := G) i k j hi hk D
  let w := (fixed U N)ᗮ.starProjection v
  have hw : w ∈ (fixed U N)ᗮ := (fixed U N)ᗮ.starProjection_apply_mem v
  have hwBound : ‖w‖ ≤ 9*ε := by
    by_cases hz : w = 0
    · rw [hz,norm_zero]
      positivity
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hz
    let ξ := ‖w‖⁻¹ • w
    have hξo : ξ ∈ (fixed U N)ᗮ := Submodule.smul_mem _ _ hw
    have hξ : ‖ξ‖ = 1 := by
      change ‖‖w‖⁻¹ • w‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hT (t : G) (ht : t ∈ tests (G := G) i k j hi hk hik D) :
        ‖U t ξ - ξ‖ ≤ ε/‖w‖ := by
      have hh := (normalizer_residual_move U N v t
        (tests_normalize i k j hi hk hik D ht)).trans (hMove t ht)
      change ‖U t w - w‖ ≤ ε at hh
      change ‖U t (‖w‖⁻¹ • w) - ‖w‖⁻¹ • w‖ ≤ _
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
    have h := relative_ninth U i k j hi hk hik D h₁ ξ hξ hξo _ (div_nonneg hε hp.le) hT
    have hh := (le_div_iff₀ hp).mp h
    linarith only [hh]
  have he : U g w - w = U g v - v := by
    change U g ((fixed U N)ᗮ.starProjection v) - (fixed U N)ᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val,map_sub]
    have hf : U g (expectation U N v) = expectation U N v :=
      (fixed U N).starProjection_apply_mem v g hg
    change U g v - U g (expectation U N v) - (v - expectation U N v) = _
    rw [hf, sub_sub_sub_cancel_right]
  rw [← he]
  calc
    _ ≤ ‖U g w‖ + ‖w‖ := norm_sub_le _ _
    _ = 2*‖w‖ := by rw [(U g).norm_map, two_mul]
    _ ≤ _ := by linarith only [hwBound]

variable [Fintype I]

theorem other_index (hq : 3 ≤ Fintype.card I) (x y : I) (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! h
  have hEq : (Finset.univ : Finset I) = {x,y} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases ha : a = x
    · exact Or.inl ha
    · exact Or.inr (h a ha)
  have hh := congrArg Finset.card hEq
  rw [Finset.card_univ, Finset.card_insert_of_notMem (by simpa using hxy),
    Finset.card_singleton] at hh
  omega

/-- The first assertion of the uniform spectral lemma, on an arbitrary
root-generated image, from displacement on the full generating span. -/
theorem entry_eighteen (hq : 3 ≤ Fintype.card I) (h₁ : (1 : A) ∈ D)
    (hGen : Algebra.adjoin (ZMod 2) (D : Set A) = ⊤) (v : H)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ x y : I, ∀ hxy : x ≠ y, ∀ a ∈ D,
      ‖U (RootSystem.root x y hxy a) v - v‖ ≤ ε)
    (x y : I) (hxy : x ≠ y) (b : A) :
    ‖U (RootSystem.root x y hxy b) v - v‖ ≤ 18*ε := by
  have hb : b ∈ Algebra.adjoin (ZMod 2) (D : Set A) := by rw [hGen]; trivial
  obtain ⟨E,hE,hE₁,hFE,hbE⟩ := exists_finite_generators D h₁ b hb
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨z,hzx,hzy⟩ := other_index hq x y hxy
  apply translation_eighteen U x z y hxy hzy hzx.symm E hE₁ v ε hε _ _
    (first_translation_mem x z y hxy hzy E hbE)
  intro t ht
  rcases ht with ⟨⟨o,a⟩,rfl⟩ | ht
  · cases o
    · exact hMove x z hzx.symm a.val (hE a.property)
    · exact hMove z x hzx a.val (hE a.property)
  · rcases ht with ht | ht
    · rw [ht]
      exact hMove x y hxy 1 h₁
    · rw [ht]
      exact hMove z y hzy 1 h₁

/-- Both assertions on any exact root-generated image, without a
factorization through the elementary-matrix group. -/
theorem abstract_uniform_gap_complex {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (hq : 3 ≤ Fintype.card I) (h₁ : (1 : A) ∈ D)
    (hGen : Algebra.adjoin (ZMod 2) (D : Set A) = ⊤)
    (π : G →* K ≃ₗᵢ[ℂ] K) (v : K) (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ x y : I, ∀ hxy : x ≠ y, ∀ a ∈ D,
      ‖π (RootSystem.root x y hxy a) v - v‖ ≤ ε) :
    (∀ x y : I, ∀ hxy : x ≠ y, ∀ b : A,
      ‖π (RootSystem.root x y hxy b) v - v‖ ≤ 18*ε) ∧
    ‖(fixed π ⊤)ᗮ.starProjection v‖ ≤ 144*(Fintype.card I : ℝ)*ε := by
  let _ := InnerProductSpace.rclikeToReal ℂ K
  have hE : ∀ x y : I, ∀ hxy : x ≠ y, ∀ b : A,
      ‖π (RootSystem.root x y hxy b) v - v‖ ≤ 18*ε :=
    entry_eighteen (realRootAction π) D hq h₁ hGen v ε hε hMove
  refine ⟨hE,?_⟩
  have h := steinberg_distance_from_18 (realRootAction π) (threeColor I)
    (threeColor_surjective hq) v ε hε hE
  simpa only [Submodule.starProjection_orthogonal_val, same_fixed_projection] using h

/-- Both assertions of §6.1 uniform gap, in the original complex
representation of the presented Steinberg group. -/
theorem steinberg_uniform_gap_complex {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (hq : 3 ≤ Fintype.card I) (h₁ : (1 : A) ∈ D)
    (hGen : Algebra.adjoin (ZMod 2) (D : Set A) = ⊤)
    (π : SteinbergPresentation.Steinberg I A →* K ≃ₗᵢ[ℂ] K) (v : K)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ x y : I, ∀ hxy : x ≠ y, ∀ a ∈ D,
      ‖π (SteinbergPresentation.gen x y hxy a) v - v‖ ≤ ε) :
    (∀ x y : I, ∀ hxy : x ≠ y, ∀ b : A,
      ‖π (SteinbergPresentation.gen x y hxy b) v - v‖ ≤ 18*ε) ∧
    ‖(fixed π ⊤)ᗮ.starProjection v‖ ≤ 144*(Fintype.card I : ℝ)*ε := by
  let _ := InnerProductSpace.rclikeToReal ℂ K
  have hE : ∀ x y : I, ∀ hxy : x ≠ y, ∀ b : A,
      ‖π (SteinbergPresentation.gen x y hxy b) v - v‖ ≤ 18*ε :=
    entry_eighteen (realRootAction π) D hq h₁ hGen v ε hε hMove
  exact ⟨hE, steinberg144_complex hq π v ε hε hE⟩

end HaltingLCS.SpectralRoots.RootUniformGap
