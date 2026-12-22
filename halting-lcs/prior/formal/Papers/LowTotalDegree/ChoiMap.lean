module

public import Papers.LowTotalDegree.Score
public import Papers.LowTotalDegree.QuadForm
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Maps of matrices and their Choi matrices (`label-free-final`, Section 2)

Source: revised `label-free-final.tex`, Section 2, first paragraph and "The score".

A linear map `X` on `M_n(ℂ)` has the Choi matrix `C_X` on `𝓗 = M_n(ℂ) ≅ ℂ^{n×n}`, with
`(C_X)_{ij,kl} = X(|j⟩⟨l|)_{ik}`. We write `ofChoi C` for the map with Choi matrix `C`, so that
`ofChoi C (A)_{ik} = ∑_{jl} C_{ij,kl} A_{jl}`.

## Main results

* `ofChoi_choiOf`, `choiOf_ofChoi` — maps and Choi matrices correspond.
* `ofChoi_vec` — the rank-one Choi matrix `|K⟩⟨K|` is the map `A ↦ K A K^*`.
* `ofChoi_adjoint` — the Hilbert–Schmidt adjoint of `ofChoi C` is `ofChoi (conjSwap C)`, where
  `conjSwap C_{ab,cd} = conj C_{ba,dc}` is the conjugation by the real structure `K ↦ K^*`.
* `IsSA` — "`C` represents a self-adjoint map", i.e. `conjSwap C = C`; `isHSSelfAdjoint_of_isSA`.
* `realStr` — `conjSwap` is a real `⋆`-algebra automorphism of `Matrix (n × n) (n × n) ℂ`, and
  `isSA_cfc` — the real functional calculus of a Hermitian `C` with `IsSA C` keeps `IsSA`
  ("They respect the real structure `K ↦ K^*` on matrix space").
* `ell`, `ell_kron` — the functional `ℓ(H) = tr(μ H μ^*)/n` with `μ(|K⟩ ⊗ |J⟩) = |JK⟩`
  satisfies `ℓ(C_P ⊗ C_Q) = t(P(I) Q^*(I))`.
* `ell_eq_sum_qf` — `ℓ(H) = (1/n) ∑_r ⟨μ^* e_r, H μ^* e_r⟩`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

/-! ### Maps and Choi matrices -/

/-- The map with Choi matrix `C`: `(ofChoi C A)_{ik} = ∑_{jl} C_{ij,kl} A_{jl}`. -/
noncomputable def ofChoi (C : Matrix (n × n) (n × n) ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := Matrix.of fun i k => ∑ j, ∑ l, C (i, j) (k, l) * A j l
  map_add' A B := by
    ext i k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq n] in
lemma ofChoi_apply (C : Matrix (n × n) (n × n) ℂ) (A : Matrix n n ℂ) (i k : n) :
    ofChoi C A i k = ∑ j, ∑ l, C (i, j) (k, l) * A j l := rfl

/-- The Choi matrix of a map, `(C_X)_{ij,kl} = X(|j⟩⟨l|)_{ik}`. -/
def choiOf (X : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun x y => X (single x.2 y.2 1) x.1 y.1

lemma choiOf_ofChoi (C : Matrix (n × n) (n × n) ℂ) : choiOf (ofChoi C) = C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [choiOf, ofChoi_apply, single_apply, ite_and]

lemma ofChoi_choiOf (X : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ofChoi (choiOf X) = X := by
  refine LinearMap.ext fun A => ?_
  have hA : A = ∑ j, ∑ l, A j l • single j l (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [smul_single, smul_eq_mul, mul_one]
  ext i k
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofChoi_apply,
    choiOf, of_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
lemma ofChoi_add (C D : Matrix (n × n) (n × n) ℂ) : ofChoi (C + D) = ofChoi C + ofChoi D := by
  ext A i k; simp [ofChoi_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
lemma ofChoi_sub (C D : Matrix (n × n) (n × n) ℂ) : ofChoi (C - D) = ofChoi C - ofChoi D := by
  ext A i k; simp [ofChoi_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq n] in
lemma ofChoi_smul (c : ℂ) (C : Matrix (n × n) (n × n) ℂ) : ofChoi (c • C) = c • ofChoi C := by
  ext A i k; simp [ofChoi_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
lemma ofChoi_sum {ι : Type*} (s : Finset ι) (C : ι → Matrix (n × n) (n × n) ℂ) :
    ofChoi (∑ i ∈ s, C i) = ∑ i ∈ s, ofChoi (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext A i k; simp [ofChoi_apply]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ofChoi_add, ih]

/-- The vectorization `|K⟩`, `|K⟩_{(i,j)} = K_{ij}`. -/
def hvec (K : Matrix n n ℂ) : n × n → ℂ := fun x => K x.1 x.2

/-- The matrix of a vector of `𝓗`. -/
def unvec (v : n × n → ℂ) : Matrix n n ℂ := Matrix.of fun i j => v (i, j)

omit [Fintype n] [DecidableEq n] in
@[simp] lemma vec_unvec (v : n × n → ℂ) : hvec (unvec v) = v := rfl

omit [DecidableEq n] in
/-- **Rank-one Choi matrices.** `|K⟩⟨K|` is the Choi matrix of `A ↦ K A K^*`. -/
lemma ofChoi_vec (K A : Matrix n n ℂ) :
    ofChoi (vecMulVec (hvec K) (star (hvec K))) A = K * A * Kᴴ := by
  ext i k
  simp only [ofChoi_apply, vecMulVec_apply, hvec, Pi.star_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ### Adjoints and the real structure -/

/-- Conjugation by the real structure `K ↦ K^*` of `𝓗`: `conjSwap C_{ab,cd} = conj C_{ba,dc}`. -/
def conjSwap (C : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun x y => star (C x.swap y.swap)

omit [Fintype n] [DecidableEq n] in
@[simp] lemma conjSwap_apply (C : Matrix (n × n) (n × n) ℂ) (x y : n × n) :
    conjSwap C x y = star (C x.swap y.swap) := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] lemma conjSwap_conjSwap (C : Matrix (n × n) (n × n) ℂ) : conjSwap (conjSwap C) = C := by
  ext x y; simp

omit [DecidableEq n] in
/-- **The adjoint map.** `⟨A, X(B)⟩ = ⟨X^*(A), B⟩` with `C_{X^*} = conjSwap C_X`. -/
theorem ofChoi_adjoint (C : Matrix (n × n) (n × n) ℂ) (A B : Matrix n n ℂ) :
    (Aᴴ * ofChoi C B).trace = ((ofChoi (conjSwap C) A)ᴴ * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, ofChoi_apply,
    conjSwap_apply,
    Prod.swap_prod_mk, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  -- both sides are `∑_{i k j l} conj(A_{ik}) C_{ij,kl} B_{jl}`
  calc ∑ k, ∑ i, ∑ j, ∑ l, star (A i k) * (C (i, j) (k, l) * B j l)
      = ∑ i, ∑ k, ∑ j, ∑ l, star (A i k) * (C (i, j) (k, l) * B j l) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, star (A i k) * (C (i, j) (k, l) * B j l) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, star (A i k) * (C (i, j) (k, l) * B j l) := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, star (A i k) * (C (i, j) (k, l) * B j l) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ k, star (A i k) * (C (i, j) (k, l) * B j l) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => by ring

/-- `C` represents a self-adjoint map. -/
def IsSA (C : Matrix (n × n) (n × n) ℂ) : Prop := conjSwap C = C

omit [DecidableEq n] in
lemma isHSSelfAdjoint_of_isSA {C : Matrix (n × n) (n × n) ℂ} (hC : IsSA C) :
    IsHSSelfAdjoint (ofChoi C) := by
  intro A B
  have := ofChoi_adjoint C A B
  rwa [hC] at this

omit [Fintype n] [DecidableEq n] in
lemma conjSwap_add (C D : Matrix (n × n) (n × n) ℂ) :
    conjSwap (C + D) = conjSwap C + conjSwap D := by
  ext x y; simp [conjSwap]

omit [Fintype n] [DecidableEq n] in
lemma conjSwap_sub (C D : Matrix (n × n) (n × n) ℂ) :
    conjSwap (C - D) = conjSwap C - conjSwap D := by
  ext x y; simp [conjSwap]

omit [Fintype n] [DecidableEq n] in
lemma conjSwap_real_smul (r : ℝ) (C : Matrix (n × n) (n × n) ℂ) :
    conjSwap ((r : ℂ) • C) = (r : ℂ) • conjSwap C := by
  ext x y; simp [conjSwap]

omit [Fintype n] [DecidableEq n] in
lemma IsSA.add {C D : Matrix (n × n) (n × n) ℂ} (hC : IsSA C) (hD : IsSA D) : IsSA (C + D) := by
  unfold IsSA at *; rw [conjSwap_add, hC, hD]

omit [Fintype n] [DecidableEq n] in
lemma IsSA.sub {C D : Matrix (n × n) (n × n) ℂ} (hC : IsSA C) (hD : IsSA D) : IsSA (C - D) := by
  unfold IsSA at *; rw [conjSwap_sub, hC, hD]

omit [Fintype n] [DecidableEq n] in
lemma IsSA.smul {C : Matrix (n × n) (n × n) ℂ} (hC : IsSA C) (r : ℝ) : IsSA ((r : ℂ) • C) := by
  unfold IsSA at *; rw [conjSwap_real_smul, hC]

omit [Fintype n] [DecidableEq n] in
lemma isSA_sum {ι : Type*} (s : Finset ι) {C : ι → Matrix (n × n) (n × n) ℂ}
    (hC : ∀ i ∈ s, IsSA (C i)) : IsSA (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold IsSA; ext; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hC a (mem_insert_self a s)).add (ih fun i hi => hC i (mem_insert_of_mem hi))

omit [Fintype n] in
lemma isSA_one : IsSA (1 : Matrix (n × n) (n × n) ℂ) := by
  unfold IsSA; ext x y
  by_cases h : x = y
  · subst h; simp
  · have h' : x.swap ≠ y.swap := fun e => h (Prod.swap_injective e)
    simp [one_apply_ne h, one_apply_ne h']

omit [DecidableEq n] in
lemma conjSwap_mul (C D : Matrix (n × n) (n × n) ℂ) :
    conjSwap (C * D) = conjSwap C * conjSwap D := by
  ext x y
  simp only [conjSwap_apply, Matrix.mul_apply, star_sum, star_mul']
  exact Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun z => by simp []

omit [Fintype n] [DecidableEq n] in
lemma conjSwap_conjTranspose (C : Matrix (n × n) (n × n) ℂ) :
    conjSwap Cᴴ = (conjSwap C)ᴴ := by
  ext x y; simp

/-- The real structure as a real `⋆`-algebra automorphism. -/
def realStr : Matrix (n × n) (n × n) ℂ ≃⋆ₐ[ℝ] Matrix (n × n) (n × n) ℂ where
  toFun := conjSwap
  invFun := conjSwap
  left_inv := conjSwap_conjSwap
  right_inv := conjSwap_conjSwap
  map_mul' := conjSwap_mul
  map_add' C D := by ext; simp
  map_smul' r C := by
    ext x y
    simp [conjSwap, Complex.real_smul]
  map_star' C := conjSwap_conjTranspose C

omit [DecidableEq n] in
lemma realStr_apply (C : Matrix (n × n) (n × n) ℂ) : realStr C = conjSwap C := rfl

omit [DecidableEq n] in
lemma continuous_realStr : Continuous (realStr (n := n)) := by
  change Continuous fun C : Matrix (n × n) (n × n) ℂ => conjSwap C
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [conjSwap_apply]
  exact (Complex.continuous_conj.comp
    ((continuous_apply y.swap).comp (continuous_apply x.swap) :
      Continuous fun C : Matrix (n × n) (n × n) ℂ => C x.swap y.swap))

/-- **The functional calculus respects the real structure.** If `C` is Hermitian and represents a
self-adjoint map, so does `f(C)` for every real function `f`. -/
theorem isSA_cfc {C : Matrix (n × n) (n × n) ℂ} (hH : C.IsHermitian) (hC : IsSA C) (f : ℝ → ℝ) :
    IsSA (cfc f C) := by
  have hsa : IsSelfAdjoint C := hH
  have hsa' : IsSelfAdjoint (realStr C) := by rw [realStr_apply, hC]; exact hsa
  have := StarAlgHomClass.map_cfc (S := ℝ) (realStr (n := n)) f C
    (by exact (Matrix.finite_real_spectrum (A := C)).continuousOn f) continuous_realStr hsa hsa'
  unfold IsSA
  rw [← realStr_apply, this, realStr_apply, hC]

/-! ### The functional `ℓ` -/

/-- Multiplication in reverse order, `μ(|K⟩ ⊗ |J⟩) = |JK⟩`, as a matrix: the entry at
`(i,k), ((a,b),(c,d))` is `1` iff `c = i`, `d = a`, `b = k`. -/
def muRev : Matrix (n × n) ((n × n) × (n × n)) ℂ :=
  Matrix.of fun r x => if x.2.1 = r.1 ∧ x.2.2 = x.1.1 ∧ x.1.2 = r.2 then 1 else 0

lemma mu_vec (K J : Matrix n n ℂ) :
    muRev *ᵥ (fun x : (n × n) × (n × n) => hvec K x.1 * hvec J x.2) = hvec (J * K) := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, muRev, of_apply, hvec, Fintype.sum_prod_type, ite_mul, one_mul,
    zero_mul, Matrix.mul_apply]
  simp only [ite_and]
  refine sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true]
  ring

/-- `ℓ(H) = tr(μ H μ^*)/n` (real part). -/
noncomputable def ell (H : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) : ℝ :=
  (muRev * H * muRevᴴ).trace.re / Fintype.card n

/-- The vector `μ^* e_r`. -/
lemma mu_conjTranspose_single (r : n × n) :
    muRevᴴ *ᵥ Pi.single r (1 : ℂ) = fun x => star (muRev r x) := by
  ext x; simp [mulVec, dotProduct, conjTranspose_apply, Pi.single_apply]

lemma diag_conj (H : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) (r : n × n) :
    (muRev * H * muRevᴴ : Matrix (n × n) (n × n) ℂ) r r =
      star (muRevᴴ *ᵥ Pi.single r (1 : ℂ)) ⬝ᵥ (H *ᵥ (muRevᴴ *ᵥ Pi.single r 1)) := by
  rw [mu_conjTranspose_single]
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `ℓ(H) = (1/n) ∑_r ⟨μ^* e_r, H μ^* e_r⟩`. -/
lemma ell_eq_sum_qf (H : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) :
    ell H = ∑ r, (1 / (Fintype.card n : ℝ)) * Score.qf H (muRevᴴ *ᵥ Pi.single r 1) := by
  unfold ell
  rw [← Finset.mul_sum, one_div_mul_eq_div]
  congr 1
  simp only [Score.qf, Matrix.trace, Matrix.diag, ← Complex.re_sum, diag_conj]

lemma sum_muRev (r : n × n) (f : (n × n) × (n × n) → ℂ) :
    ∑ x, muRev r x * f x = ∑ a, f ((a, r.2), (r.1, a)) := by
  simp only [muRev, of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and]
  refine sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true]

lemma sum_muRev' (r : n × n) (f : (n × n) × (n × n) → ℂ) :
    ∑ x, f x * star (muRev r x) = ∑ a, f ((a, r.2), (r.1, a)) := by
  rw [← sum_muRev]
  refine sum_congr rfl fun x _ => ?_
  simp only [muRev, of_apply]
  split_ifs <;> simp

/-- `ℓ` in coordinates. -/
lemma ell_coord (H : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) :
    ell H = (∑ i, ∑ k, ∑ a, ∑ a', H ((a, k), (i, a)) ((a', k), (i, a'))).re /
      Fintype.card n := by
  unfold ell
  congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [sum_muRev']
  rw [Finset.sum_comm]
  simp only [sum_muRev]
  exact Finset.sum_comm

/-- **`ℓ(C_P ⊗ C_Q) = t(P(I) Q^*(I))`** for Hermitian `C_Q`. -/
theorem ell_kron (C D : Matrix (n × n) (n × n) ℂ) (hD : D.IsHermitian) :
    ell (C ⊗ₖ D) = (ofChoi C 1 * ofChoi (conjSwap D) 1).trace.re / Fintype.card n := by
  rw [ell_coord]
  congr 2
  simp only [kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, ofChoi_apply,
    Matrix.one_apply, conjSwap_apply, Prod.swap_prod_mk, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul_sum]
  have hs : ∀ x y, star (D x y) = D y x := fun x y => by
    rw [← hD.apply y x]
  simp only [hs]
  -- LHS `∑_m ∑_k ∑_a ∑_a'`, RHS `∑_a ∑_a' ∑_k ∑_m`
  calc ∑ m, ∑ k, ∑ a, ∑ a', C (a, k) (a', k) * D (m, a) (m, a')
      = ∑ k, ∑ m, ∑ a, ∑ a', C (a, k) (a', k) * D (m, a) (m, a') := Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ m, ∑ a', C (a, k) (a', k) * D (m, a) (m, a') :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ a', ∑ m, C (a, k) (a', k) * D (m, a) (m, a') :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ a', ∑ m, C (a, k) (a', k) * D (m, a) (m, a') := Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ k, ∑ m, C (a, k) (a', k) * D (m, a) (m, a') :=
        sum_congr rfl fun _ _ => Finset.sum_comm

end Papers.LowTotalDegree.ChoiMap
