module

public import Papers.LowTotalDegree.PairCoord
import Mathlib.Tactic

/-!
# Composition of CP maps at the level of Choi matrices

Source: revised `label-free-final.tex`, Section 2, first paragraph ("Conversely every positive
Choi matrix gives a finite Kraus list by spectral decomposition"), used in Section 2.3.

## Main results

* `exists_kraus` — a positive Choi matrix is `∑_i |K_i⟩⟨K_i|`, so `ofChoi C (A) = ∑ K_i A K_i^*`.
* `isPositiveMap_ofChoi` — a CP map is positive.
* `comp`, `ofChoi_comp` — the Choi matrix of a composition.
* `comp_posSemidef` — compositions of CP maps are CP.
* `comp_add_left`, `comp_sub_left`, `comp_sum_left`, … — bilinearity.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "𝓜" n => Matrix (n × n) (n × n) ℂ

omit [DecidableEq n] in
/-- **Kraus decomposition.** A positive Choi matrix is a sum of rank-one atoms. -/
theorem exists_kraus {C : 𝓜 n} (hC : C.PosSemidef) :
    ∃ b : n × n → n × n → ℂ, C = ∑ i, vecMulVec (b i) (star (b i)) := by
  classical
  set hH := hC.isHermitian
  refine ⟨fun i => (Real.sqrt (hH.eigenvalues i) : ℂ) •
    ((hH.eigenvectorUnitary : 𝓜 n) *ᵥ Pi.single i 1), ?_⟩
  have h1 : C = (hH.eigenvectorUnitary : 𝓜 n) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : 𝓜 n)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  rw [← sum_vecMulVec_col] at h1
  refine h1.trans (sum_congr rfl fun i _ => ?_)
  rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul]
  congr 1
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hC.eigenvalues_nonneg i)]

omit [DecidableEq n] in
lemma ofChoi_kraus {ι : Type*} [Fintype ι] (b : ι → n × n → ℂ) (A : Matrix n n ℂ) :
    ofChoi (∑ i, vecMulVec (b i) (star (b i))) A = ∑ i, unvec (b i) * A * (unvec (b i))ᴴ := by
  rw [ofChoi_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← ofChoi_vec, vec_unvec]

omit [DecidableEq n] in
/-- **CP maps are positive.** -/
theorem isPositiveMap_ofChoi {C : 𝓜 n} (hC : C.PosSemidef) : IsPositiveMap (ofChoi C) := by
  intro A hA
  obtain ⟨b, rfl⟩ := exists_kraus hC
  rw [ofChoi_kraus]
  exact posSemidef_sum _ fun i _ => hA.mul_mul_conjTranspose_same _

/-- The Choi matrix of the composition `X ∘ Y`. -/
noncomputable def comp (C D : 𝓜 n) : 𝓜 n := choiOf (ofChoi C ∘ₗ ofChoi D)

lemma ofChoi_comp (C D : 𝓜 n) : ofChoi (comp C D) = ofChoi C ∘ₗ ofChoi D := ofChoi_choiOf _

omit [DecidableEq n] in
lemma ofChoi_injective : Function.Injective (ofChoi (n := n)) := fun C D h => by
  classical
  rw [← choiOf_ofChoi C, h, choiOf_ofChoi]

/-- **Compositions of CP maps are CP.** -/
theorem comp_posSemidef {C D : 𝓜 n} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (comp C D).PosSemidef := by
  obtain ⟨b, hb⟩ := exists_kraus hC
  obtain ⟨c, hc⟩ := exists_kraus hD
  have : comp C D = ∑ x : (n × n) × (n × n),
      vecMulVec (hvec (unvec (b x.1) * unvec (c x.2)))
        (star (hvec (unvec (b x.1) * unvec (c x.2)))) := by
    refine ofChoi_injective (LinearMap.ext fun A => ?_)
    rw [ofChoi_comp, LinearMap.comp_apply, hb, hc, ofChoi_kraus, ofChoi_kraus, ofChoi_sum,
      LinearMap.sum_apply]
    simp only [ofChoi_vec, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc,
      Fintype.sum_prod_type]
  rw [this]
  exact posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star _

omit [DecidableEq n] in
lemma ofChoi_zero : ofChoi (0 : 𝓜 n) = 0 := by
  ext A i k; simp [ofChoi_apply]

omit [Fintype n] in
lemma choiOf_zero : choiOf (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by
  ext; simp [choiOf]

lemma comp_zero_left (D : 𝓜 n) : comp 0 D = 0 := by
  simp only [comp, ofChoi_zero, LinearMap.zero_comp, choiOf_zero]

lemma comp_zero_right (C : 𝓜 n) : comp C 0 = 0 := by
  simp only [comp, ofChoi_zero, LinearMap.comp_zero, choiOf_zero]

omit [Fintype n] in
lemma choiOf_add (X Y : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiOf (X + Y) = choiOf X + choiOf Y := by
  ext; simp [choiOf]

omit [Fintype n] in
lemma choiOf_sub (X Y : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiOf (X - Y) = choiOf X - choiOf Y := by
  ext; simp [choiOf]

omit [Fintype n] in
lemma choiOf_smul (c : ℂ) (X : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiOf (c • X) = c • choiOf X := by
  ext; simp [choiOf]

lemma comp_add_left (C C' D : 𝓜 n) : comp (C + C') D = comp C D + comp C' D := by
  simp only [comp, ofChoi_add, LinearMap.add_comp, choiOf_add]

lemma comp_add_right (C D D' : 𝓜 n) : comp C (D + D') = comp C D + comp C D' := by
  simp only [comp, ofChoi_add, LinearMap.comp_add, choiOf_add]

lemma comp_sub_left (C C' D : 𝓜 n) : comp (C - C') D = comp C D - comp C' D := by
  simp only [comp, ofChoi_sub, LinearMap.sub_comp, choiOf_sub]

lemma comp_sub_right (C D D' : 𝓜 n) : comp C (D - D') = comp C D - comp C D' := by
  simp only [comp, ofChoi_sub, LinearMap.comp_sub, choiOf_sub]

lemma comp_smul_left (c : ℂ) (C D : 𝓜 n) : comp (c • C) D = c • comp C D := by
  simp only [comp, ofChoi_smul, LinearMap.smul_comp, choiOf_smul]

lemma comp_smul_right (c : ℂ) (C D : 𝓜 n) : comp C (c • D) = c • comp C D := by
  simp only [comp, ofChoi_smul, LinearMap.comp_smul, choiOf_smul]

lemma comp_sum_left {ι : Type*} (s : Finset ι) (C : ι → 𝓜 n) (D : 𝓜 n) :
    comp (∑ i ∈ s, C i) D = ∑ i ∈ s, comp (C i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, comp_zero_left]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, comp_add_left, ih]

lemma comp_sum_right {ι : Type*} (s : Finset ι) (C : 𝓜 n) (D : ι → 𝓜 n) :
    comp C (∑ i ∈ s, D i) = ∑ i ∈ s, comp C (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, comp_zero_right]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, comp_add_right, ih]

end Papers.LowTotalDegree.ChoiMap
