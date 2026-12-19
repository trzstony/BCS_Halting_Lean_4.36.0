module

public import Papers.LowTotalDegree.Stability
public import Papers.LowTotalDegree.Spectral
import Mathlib.Tactic

/-!
# The agreement check as an operation on Choi matrices

The weighted operator sandwich and its product-overlap contraction from section 4 of
`revised/label-free-final.tex`. The weights and compressed projections are kept separate, so
that a single iteration acts on the Choi matrix without making any choice of Kraus decomposition.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {n I : Type*} [Fintype n] [Fintype I]

/-- Matrix of the operation on vectorized operators that multiplies by `Z` on both sides. -/
def sandwichMatrix (Z : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun a b => Z a.1 b.1 * Z b.2 a.2

omit [Fintype n] in
lemma sandwichMatrix_adjoint {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (sandwichMatrix Z)ᴴ = sandwichMatrix Z := by
  ext a b
  have h (i j : n) : star (Z j i) = Z i j := congrFun (congrFun hZ i) j
  simp only [conjTranspose_apply, sandwichMatrix, of_apply, star_mul', h]

omit [Fintype n] in
lemma sandwichMatrix_swap {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    conjSwap (sandwichMatrix Z) = sandwichMatrix Z := by
  ext a b
  have h (i j : n) : star (Z j i) = Z i j := congrFun (congrFun hZ i) j
  simp only [conjSwap_apply, sandwichMatrix, of_apply, star_mul', Prod.fst_swap, Prod.snd_swap, h]
  ring

/-- Vectorized compression carries product vectors to product vectors. -/
lemma sandwichMatrix_prodVec {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (u v : n → ℂ) :
    sandwichMatrix Z *ᵥ prodVec u v = prodVec (Z *ᵥ u) (Z *ᵥ v) := by
  ext p
  have h (i j : n) : star (Z j i) = Z i j := congrFun (congrFun hZ i) j
  simp only [sandwichMatrix, prodVec, mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    star_sum, star_mul', h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Vectorized left and right multiplication `W ↦ Z W Z`. -/
lemma sandwichMatrix_hvec (Z W : Matrix n n ℂ) :
    sandwichMatrix Z *ᵥ hvec W = hvec (Z * W * Z) := by
  ext p
  simp only [sandwichMatrix, hvec, mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The positive linear operation on Choi matrices induced by weighted compressions. -/
noncomputable def agreementCheck (w : I → ℝ) (Z : I → Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ →ₗ[ℝ] Matrix (n × n) (n × n) ℂ where
  toFun C := ∑ i, (w i : ℂ) • (sandwichMatrix (Z i) * C * (sandwichMatrix (Z i))ᴴ)
  map_add' C D := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' r C := by
    simp only [RingHom.id_apply, rsmul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
      smul_smul, mul_comm]

lemma agreementCheck_pos {C : Matrix (n × n) (n × n) ℂ}
    (hC : C.PosSemidef) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (Z : I → Matrix n n ℂ) :
    (agreementCheck w Z C).PosSemidef := by
  refine posSemidef_sum _ fun i _ => ?_
  rw [← rsmul]
  exact psd_real_smul (hC.mul_mul_conjTranspose_same _) (hw i)

lemma agreementCheck_sa {C : Matrix (n × n) (n × n) ℂ}
    (hC : IsSA C) (w : I → ℝ) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) : IsSA (agreementCheck w Z C) := by
  apply isSA_sum
  intro i _
  apply IsSA.smul
  unfold IsSA at hC ⊢
  rw [conjSwap_mul, conjSwap_mul, conjSwap_conjTranspose, sandwichMatrix_swap (hZ i), hC]

/-- On a rank-one Choi matrix the check is the weighted sum of compressed Kraus atoms. -/
lemma sandwich_atom (Z W : Matrix n n ℂ) :
    sandwichMatrix Z * vecMulVec (hvec W) (star (hvec W)) * (sandwichMatrix Z)ᴴ =
      vecMulVec (hvec (Z * W * Z)) (star (hvec (Z * W * Z))) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← star_mulVec, sandwichMatrix_hvec]

/-- On Choi data the check really executes a sandwich on each Kraus operator. -/
theorem ofChoi_agreementCheck {w : I → ℝ} {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) {C : Matrix (n × n) (n × n) ℂ} (hC : C.PosSemidef)
    (X : Matrix n n ℂ) :
    ofChoi (agreementCheck w Z C) X = ∑ i, (w i : ℂ) •
      (Z i * ofChoi C (Z i * X * Z i) * Z i) := by
  obtain ⟨b, rfl⟩ := exists_kraus hC
  change ofChoi (∑ i, (w i : ℂ) • (sandwichMatrix (Z i) *
    (∑ j, vecMulVec (b j) (star (b j))) * (sandwichMatrix (Z i))ᴴ)) X = _
  rw [ofChoi_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [ofChoi_smul, LinearMap.smul_apply]
  congr 1
  rw [ofChoi_kraus]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [ofChoi_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  have ha : sandwichMatrix (Z i) * vecMulVec (b j) (star (b j)) * (sandwichMatrix (Z i))ᴴ =
      vecMulVec (hvec (Z i * unvec (b j) * Z i)) (star (hvec (Z i * unvec (b j) * Z i))) := by
    simpa only [vec_unvec] using sandwich_atom (Z i) (unvec (b j))
  rw [ha, ofChoi_vec, conjTranspose_mul, conjTranspose_mul, (hZ i).eq]
  simp only [Matrix.mul_assoc]

/-- The check's output marginal is dominated by the averaged conjugation of the input marginal. -/
theorem agreementCheck_marginal [DecidableEq n] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    (hZsq : ∀ i, (1 - Z i * Z i).PosSemidef)
    {C : Matrix (n × n) (n × n) ℂ} (hC : C.PosSemidef) :
    ((∑ i, (w i : ℂ) • (Z i * ofChoi C 1 * Z i)) -
        ofChoi (agreementCheck w Z C) 1).PosSemidef := by
  have hi (i : I) :
      (Z i * ofChoi C 1 * Z i - Z i * ofChoi C (Z i * Z i) * Z i).PosSemidef := by
    have hp : (ofChoi C (1 - Z i * Z i)).PosSemidef :=
      isPositiveMap_ofChoi hC (1 - Z i * Z i) (hZsq i)
    have h := hp.mul_mul_conjTranspose_same (Z i)
    simpa only [(hZ i).eq, map_sub, Matrix.mul_sub, Matrix.sub_mul] using h
  have hsum : (∑ i, w i •
      (Z i * ofChoi C 1 * Z i - Z i * ofChoi C (Z i * Z i) * Z i)).PosSemidef :=
    posSemidef_sum univ fun i _ => (hi i).smul (hw i)
  rw [ofChoi_agreementCheck (w := w) hZ hC]
  simpa only [rsmul, smul_sub, Finset.sum_sub_distrib, Matrix.mul_one] using hsum

/-- Each term of the check tests the input on the compressed product vectors. -/
lemma ovC_agreementCheck (w : I → ℝ) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) (C : Matrix (n × n) (n × n) ℂ) (u v : n → ℂ) :
    (ovC (agreementCheck w Z C) u v).re =
      ∑ i, w i * (ovC C (Z i *ᵥ u) (Z i *ᵥ v)).re := by
  change (ovC (∑ i, (w i : ℂ) • (sandwichMatrix (Z i) * C * (sandwichMatrix (Z i))ᴴ)) u v).re = _
  unfold ovC
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum, smul_eq_mul,
    Complex.re_ofReal_mul]
  refine sum_congr rfl fun i _ => congrArg (fun z : ℂ => w i * z.re) ?_
  have hleft : star (prodVec u v) ᵥ* sandwichMatrix (Z i) =
      star (sandwichMatrix (Z i) *ᵥ prodVec u v) := by
    rw [star_mulVec, sandwichMatrix_adjoint (hZ i)]
  rw [← mulVec_mulVec, ← mulVec_mulVec, sandwichMatrix_adjoint (hZ i),
    dotProduct_mulVec, hleft, sandwichMatrix_prodVec (hZ i)]

/-- The check contracts maximum product overlap by its maximum squared survival on products. -/
theorem agreementCheck_overlap [Nonempty n] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    {ρ : ℝ} (hρ : ∀ u v : n → ℂ, nsq u = 1 → nsq v = 1 →
      ∑ i, w i * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v) ≤ ρ)
    {C : Matrix (n × n) (n × n) ℂ} (hC : C.PosSemidef) :
    Nc (agreementCheck w Z C) ≤ ρ * Nc C := by
  apply Nc_le
  intro u v hu hv
  rw [ovC_agreementCheck w hZ]
  calc
    _ ≤ ∑ i, w i * (Nc C * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ovC_le_Nc C _ _) (hw i)
    _ = (∑ i, w i * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v)) * Nc C := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hρ u v hu hv) (Nc_nonneg hC)

/-- If squared survival is bounded by two-outcome probabilities, an average bound on the
absolute bias of the first vector already gives the required product-overlap estimate. -/
theorem paired_survival_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (Z : I × Bool → Matrix n n ℂ) (u v : n → ℂ) (a b : I → ℝ)
    (hb : ∀ i, |b i| ≤ 1)
    (hu : ∀ i f, nsq (Z (i, f) *ᵥ u) ≤ (1 + (if f then 1 else -1) * a i) / 2)
    (hv : ∀ i f, nsq (Z (i, f) *ᵥ v) ≤ (1 + (if f then 1 else -1) * b i) / 2)
    {c : ℝ} (hBias : ∑ i, w i * |a i| ≤ 1 - c / 2) :
    ∑ p : I × Bool, w p.1 * nsq (Z p *ᵥ u) * nsq (Z p *ᵥ v) ≤ 1 - c / 4 := by
  rw [Fintype.sum_prod_type]
  have hprod (i : I) (f : Bool) :
      nsq (Z (i, f) *ᵥ u) * nsq (Z (i, f) *ᵥ v) ≤
        ((1 + (if f then 1 else -1) * a i) / 2) *
          ((1 + (if f then 1 else -1) * b i) / 2) :=
    mul_le_mul (hu i f) (hv i f) (nsq_nonneg _) ((nsq_nonneg _).trans (hu i f))
  have hab (i : I) : a i * b i ≤ |a i| := by
    calc
      _ ≤ |a i * b i| := le_abs_self _
      _ = |a i| * |b i| := abs_mul _ _
      _ ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
      _ = _ := mul_one _
  calc
    _ ≤ ∑ i, w i * ((1 + |a i|) / 2) := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_bool]
      have h₀ := mul_le_mul_of_nonneg_left (hprod i false) (hw i)
      have h₁ := mul_le_mul_of_nonneg_left (hprod i true) (hw i)
      simp only [Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
      have h₂ := mul_le_mul_of_nonneg_left (hab i) (hw i)
      nlinarith only [h₀, h₁, h₂]
    _ = ((∑ i, w i) + ∑ i, w i * |a i|) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact sum_congr rfl fun i _ => by ring
    _ = (1 + ∑ i, w i * |a i|) / 2 := by rw [hw1]
    _ ≤ _ := by linarith

/-- Repeated agreement checks remain completely positive and multiply the overlap bounds. -/
theorem agreementCheck_iterate_overlap [Nonempty n] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ∀ u v : n → ℂ, nsq u = 1 → nsq v = 1 →
      ∑ i, w i * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v) ≤ ρ)
    {C : Matrix (n × n) (n × n) ℂ} (hC : C.PosSemidef) (k : ℕ) :
    ((agreementCheck w Z)^[k] C).PosSemidef ∧
      Nc ((agreementCheck w Z)^[k] C) ≤ ρ ^ k * Nc C := by
  induction k with
  | zero => simp [hC]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨agreementCheck_pos ih.1 hw Z, (agreementCheck_overlap hw hZ hρ ih.1).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hρ₀

end Papers.LowTotalDegree.Joint
