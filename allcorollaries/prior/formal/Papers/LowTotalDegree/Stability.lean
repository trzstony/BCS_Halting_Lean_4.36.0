module

public import Papers.LowTotalDegree.Competing
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Theorem 2.1 of `label-free-final` (`th:stability`), assembled

Source: revised `label-free-final.tex`, Section 2: the statement of Theorem `th:stability`, the
paragraph defining `N`, Section 2.1 ("The domain", "Minimax") and Section 2.3.

Here `N` is the maximum product overlap of a Choi matrix,
`N(C) = max_{‖u‖ = ‖v‖ = 1} ⟨u ⊗ v̄, C (u ⊗ v̄)⟩ = max ⟨u, X(vv^*) u⟩`.

## Main results

* `Nc`, `ovC_le_Nc`, `continuous_Nc`, `Nc_add_le`, `Nc_smul`, `Nc_mono` — `N` is a continuous,
  subadditive, homogeneous, monotone real function of the Choi matrix.
* `Nc_comp_right`, `Nc_comp_left`, `Nc_le_one` — for self-adjoint admissible `B`,
  `N(XB), N(BX) ≤ N(X)` and `N(B) ≤ 1`.
* `eq_zero_of_Nc_eq_zero`, `norm_apply_le_Nc` — on positive Choi matrices `N` controls every
  entry, so `N(Γ) > 0` for `Γ ≠ 0` and bounded `N` gives compact sets.
* `stability` — **Theorem 2.1**: under (i) and (ii), some nonzero self-adjoint admissible CP map
  `Γ` has `N(𝓛Γ) ≥ N(Γ)/2`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset Choi Filter Topology
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

local notation "𝓜" n => Matrix (n × n) (n × n) ℂ

set_option linter.unusedSectionVars false

/-! ### Rank-one decompositions of positive matrices -/

lemma sum_vecMulVec_col' {m ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix m ι ℂ)
    (c : ι → ℂ) :
    ∑ i, c i • vecMulVec (G *ᵥ Pi.single i 1) (star (G *ᵥ Pi.single i 1)) =
      G * diagonal c * Gᴴ := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mulVec_single_one, col_apply,
    Pi.star_apply, smul_eq_mul, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sum_congr rfl fun i _ => by ring

/-- A positive matrix is a sum of rank-one atoms `|b_i⟩⟨b_i|`. -/
lemma psd_gram {m : Type*} [Fintype m] {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    ∃ b : m → m → ℂ, X = ∑ i, vecMulVec (b i) (star (b i)) := by
  classical
  set hH := hX.isHermitian
  refine ⟨fun i => (Real.sqrt (hH.eigenvalues i) : ℂ) •
    ((hH.eigenvectorUnitary : Matrix m m ℂ) *ᵥ Pi.single i 1), ?_⟩
  have h1 : X = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  rw [← sum_vecMulVec_col'] at h1
  refine h1.trans (sum_congr rfl fun i _ => ?_)
  rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul]
  congr 1
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]

lemma qf_vecMulVec' {m : Type*} [Fintype m] (b u : m → ℂ) :
    star u ⬝ᵥ (vecMulVec b (star b) *ᵥ u) = (Complex.normSq (ip b u) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [ip, dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, RCLike.star_def, map_sum,
    map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma trace_vecMulVec' {m : Type*} [Fintype m] (b : m → ℂ) :
    (vecMulVec b (star b)).trace = (nsq b : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, nsq, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, RCLike.star_def]
  exact sum_congr rfl fun _ _ => by ring

/-- `⟨u, X u⟩ ≤ ‖u‖² tr X` for positive `X`. -/
lemma qf_le_trace {X : Matrix n n ℂ} (hX : X.PosSemidef) (u : n → ℂ) :
    (star u ⬝ᵥ (X *ᵥ u)).re ≤ nsq u * X.trace.re := by
  obtain ⟨b, rfl⟩ := psd_gram hX
  simp only [sum_mulVec, dotProduct_sum, qf_vecMulVec', Matrix.trace_sum, trace_vecMulVec',
    Complex.re_sum, Complex.ofReal_re, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := normSq_ip_le (b i) u
  linarith [mul_comm (nsq u) (nsq (b i))]

/-! ### The overlap as a quadratic form of the map -/

lemma ovC_eq_map (C : 𝓜 n) (u v : n → ℂ) :
    ovC C u v = star u ⬝ᵥ (ofChoi C (vecMulVec v (star v)) *ᵥ u) := by
  simp only [ovC, prodVec, dotProduct, mulVec, ofChoi_apply, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ovC_zero_left (C : 𝓜 n) (v : n → ℂ) : ovC C 0 v = 0 := by
  have : prodVec (0 : n → ℂ) v = 0 := by ext x; simp [prodVec]
  simp [ovC, this]

lemma ovC_smul_vec (C : 𝓜 n) (a b : ℂ) (u v : n → ℂ) :
    ovC C (a • u) (b • v) = (Complex.normSq a * Complex.normSq b : ℝ) * ovC C u v := by
  have : prodVec (a • u) (b • v) = (a * star b) • prodVec u v := by
    ext x; simp only [prodVec, Pi.smul_apply, smul_eq_mul, star_mul']; ring
  have e : star (a * star b) * (a * star b) =
      ((Complex.normSq a * Complex.normSq b : ℝ) : ℂ) := by
    simp only [star_mul', RCLike.star_def, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
      Complex.conj_conj]
    ring
  rw [ovC, ovC, this, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, e]

lemma nsq_smul (a : ℂ) (u : n → ℂ) : nsq (a • u) = Complex.normSq a * nsq u := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

lemma nsq_nonneg (u : n → ℂ) : 0 ≤ nsq u := sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma nsq_eq_zero {u : n → ℂ} (h : nsq u = 0) : u = 0 := by
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (u j)).mp h i
    (mem_univ _)
  simpa using this

lemma nsq_single [DecidableEq n] (i : n) : nsq (Pi.single i (1 : ℂ)) = 1 := by
  simp [nsq, Pi.single_apply, apply_ite Complex.normSq]

/-! ### `N` on Choi matrices -/

/-- The unit sphere `{u : ‖u‖ = 1}`. -/
def sph (n : Type*) [Fintype n] : Set (n → ℂ) := {u | nsq u = 1}

lemma continuous_nsq : Continuous (nsq (n := n)) := by
  unfold nsq; fun_prop

lemma isCompact_sph : IsCompact (sph n) := by
  refine (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_eq continuous_nsq continuous_const) fun u hu i _ => ?_
  have h1 : Complex.normSq (u i) ≤ nsq u :=
    single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (mem_univ i)
  rw [sph, Set.mem_ofPred_eq] at hu
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (u i)]

/-- The real product overlap. -/
noncomputable def ovR (C : 𝓜 n) (p : (n → ℂ) × (n → ℂ)) : ℝ := (ovC C p.1 p.2).re

lemma continuous_ovR : Continuous fun q : (𝓜 n) × ((n → ℂ) × (n → ℂ)) => ovR q.1 q.2 := by
  unfold ovR ovC prodVec
  simp only [dotProduct, mulVec, Pi.star_apply]
  fun_prop

/-- **The maximum product overlap** `N(C)`. -/
noncomputable def Nc (C : 𝓜 n) : ℝ := sSup (ovR C '' (sph n ×ˢ sph n))

lemma isCompact_sph2 : IsCompact (sph n ×ˢ sph n) := isCompact_sph.prod isCompact_sph

lemma bddAbove_ovR (C : 𝓜 n) : BddAbove (ovR C '' (sph n ×ˢ sph n)) :=
  (isCompact_sph2.image (continuous_ovR.comp (Continuous.prodMk continuous_const
    continuous_id))).bddAbove

lemma sph_nonempty [Nonempty n] : (sph n).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary n) 1, nsq_single _⟩

lemma ovR_le_Nc (C : 𝓜 n) {u v : n → ℂ} (hu : u ∈ sph n) (hv : v ∈ sph n) :
    (ovC C u v).re ≤ Nc C :=
  le_csSup (bddAbove_ovR C) ⟨(u, v), ⟨hu, hv⟩, rfl⟩

lemma Nc_le [Nonempty n] {C : 𝓜 n} {c : ℝ}
    (h : ∀ u v, nsq u = 1 → nsq v = 1 → (ovC C u v).re ≤ c) : Nc C ≤ c := by
  refine csSup_le ((sph_nonempty.prod sph_nonempty).image _) ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact h u v hu hv

/-- `⟨u ⊗ v̄, C (u ⊗ v̄)⟩ ≤ N(C) ‖u‖² ‖v‖²` for all `u`, `v`. -/
lemma ovC_le_Nc (C : 𝓜 n) (u v : n → ℂ) : (ovC C u v).re ≤ Nc C * nsq u * nsq v := by
  by_cases hu : nsq u = 0
  · rw [nsq_eq_zero hu, ovC_zero_left]; simp [nsq]
  by_cases hv : nsq v = 0
  · have : prodVec u v = 0 := by ext x; simp [prodVec, nsq_eq_zero hv]
    simp [ovC, this, hv]
  have hu0 : 0 < nsq u := lt_of_le_of_ne (nsq_nonneg u) (Ne.symm hu)
  have hv0 : 0 < nsq v := lt_of_le_of_ne (nsq_nonneg v) (Ne.symm hv)
  set a : ℂ := (((Real.sqrt (nsq u))⁻¹ : ℝ) : ℂ)
  set b : ℂ := (((Real.sqrt (nsq v))⁻¹ : ℝ) : ℂ)
  have ha : Complex.normSq a = (nsq u)⁻¹ := by
    simp only [a, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hu0.le]
  have hb : Complex.normSq b = (nsq v)⁻¹ := by
    simp only [b, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hv0.le]
  have h1 : a • u ∈ sph n := by
    simp only [sph, Set.mem_ofPred_eq, nsq_smul, ha, inv_mul_cancel₀ hu]
  have h2 : b • v ∈ sph n := by
    simp only [sph, Set.mem_ofPred_eq, nsq_smul, hb, inv_mul_cancel₀ hv]
  have := ovR_le_Nc C h1 h2
  rw [ovC_smul_vec, ha, hb, Complex.re_ofReal_mul] at this
  have hpos : 0 < (nsq u)⁻¹ * (nsq v)⁻¹ := by positivity
  have e : (ovC C u v).re = ((nsq u)⁻¹ * (nsq v)⁻¹ * (ovC C u v).re) * (nsq u * nsq v) := by
    field_simp
  rw [e]
  calc ((nsq u)⁻¹ * (nsq v)⁻¹ * (ovC C u v).re) * (nsq u * nsq v)
      ≤ Nc C * (nsq u * nsq v) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = Nc C * nsq u * nsq v := by ring

lemma continuous_Nc : Continuous (Nc (n := n)) :=
  isCompact_sph2.continuous_sSup (f := fun C p => ovR C p) continuous_ovR

lemma Nc_add_le [Nonempty n] (C D : 𝓜 n) : Nc (C + D) ≤ Nc C + Nc D :=
  Nc_le fun u v hu hv => by
    rw [ovC_add, Complex.add_re]
    exact add_le_add (ovR_le_Nc C hu hv) (ovR_le_Nc D hu hv)

lemma Nc_smul_le [Nonempty n] {c : ℝ} (hc : 0 ≤ c) (C : 𝓜 n) :
    Nc ((c : ℂ) • C) ≤ c * Nc C :=
  Nc_le fun u v hu hv => by
    rw [ovC_smul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (ovR_le_Nc C hu hv) hc

lemma Nc_smul [Nonempty n] {c : ℝ} (hc : 0 < c) (C : 𝓜 n) : Nc ((c : ℂ) • C) = c * Nc C := by
  refine le_antisymm (Nc_smul_le hc.le C) ?_
  have := Nc_smul_le (inv_nonneg.mpr hc.le) ((c : ℂ) • C)
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul] at this
  rw [← le_div_iff₀' hc]
  rwa [div_eq_inv_mul]

lemma Nc_mono [Nonempty n] {C D : 𝓜 n} (h : (D - C).PosSemidef) : Nc C ≤ Nc D :=
  Nc_le fun u v hu hv => (ovC_mono h u v).trans (ovR_le_Nc D hu hv)

lemma ovC_nonneg {C : 𝓜 n} (hC : C.PosSemidef) (u v : n → ℂ) : 0 ≤ (ovC C u v).re := by
  have := hC.re_dotProduct_nonneg (prodVec u v)
  simpa [ovC, RCLike.re_to_complex] using this

lemma Nc_nonneg [Nonempty n] {C : 𝓜 n} (hC : C.PosSemidef) : 0 ≤ Nc C := by
  obtain ⟨u, hu⟩ := sph_nonempty (n := n)
  exact (ovC_nonneg hC u u).trans (ovR_le_Nc C hu hu)


/-! ### `N` controls the entries of a positive Choi matrix -/

omit [Fintype n] in
lemma prodVec_single [DecidableEq n] (i j : n) :
    prodVec (Pi.single i (1 : ℂ)) (Pi.single j 1) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [prodVec, ha, hb]

lemma ovC_single [DecidableEq n] (C : 𝓜 n) (i j : n) :
    ovC C (Pi.single i 1) (Pi.single j 1) = C (i, j) (i, j) := by
  rw [ovC, prodVec_single, mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

lemma diag_le_Nc (C : 𝓜 n) (x : n × n) : (C x x).re ≤ Nc C := by
  classical
  have := ovR_le_Nc C (nsq_single x.1) (nsq_single x.2)
  rwa [ovC_single] at this

/-- **`N` bounds the entries.** For positive `C`, `|C_{xy}| ≤ N(C)`. -/
lemma norm_apply_le_Nc {C : 𝓜 n} (hC : C.PosSemidef) (x y : n × n) : ‖C x y‖ ≤ Nc C := by
  obtain ⟨b, hb⟩ := psd_gram hC
  have hd : ∀ z, (C z z).re = ∑ i, ‖b i z‖ ^ 2 := fun z => by
    rw [hb]
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum,
      RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h1 : ‖C x y‖ ≤ ∑ i, ‖b i x‖ * ‖b i y‖ := by
    rw [hb]
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖b i x‖ * ‖b i y‖ ≤ ((C x x).re + (C y y).re) / 2 := by
    rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖b i x‖ - ‖b i y‖)]
  linarith [diag_le_Nc C x, diag_le_Nc C y]

lemma eq_zero_of_Nc_le_zero {C : 𝓜 n} (hC : C.PosSemidef) (h : Nc C ≤ 0) : C = 0 := by
  ext x y
  exact norm_le_zero_iff.mp ((norm_apply_le_Nc hC x y).trans h)

/-- Positive Choi matrices with bounded `N` form a compact set. -/
lemma isCompact_psd_Nc_le (c : ℝ) : IsCompact {C : 𝓜 n | C.PosSemidef ∧ Nc C ≤ c} := by
  have hbox : IsCompact (Set.univ.pi fun _ : n × n =>
      Set.univ.pi fun _ : n × n => Metric.closedBall (0 : ℂ) c) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset (isClosed_setOfPred_posSemidef.inter
    (isClosed_le continuous_Nc continuous_const)) ?_
  rintro C ⟨hC, hN⟩ x _ y _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_apply_le_Nc hC x y).trans hN

/-! ### Composition: entries, associativity, adjoints, continuity -/

lemma comp_apply [DecidableEq n] (C D : 𝓜 n) (x y : n × n) :
    comp C D x y = ∑ a, ∑ b, C (x.1, a) (y.1, b) * D (a, x.2) (b, y.2) := by
  simp only [comp, choiOf, of_apply, LinearMap.comp_apply, ofChoi_apply, single_apply,
    mul_ite, mul_one, mul_zero, ite_and, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq]

lemma comp_assoc [DecidableEq n] (A B C : 𝓜 n) : comp (comp A B) C = comp A (comp B C) :=
  ofChoi_injective (by simp only [ofChoi_comp, LinearMap.comp_assoc])

/-- The adjoint of a composition: `(XY)^* = Y^* X^*`. -/
lemma conjSwap_comp [DecidableEq n] (A B : 𝓜 n) :
    conjSwap (comp A B) = comp (conjSwap B) (conjSwap A) := by
  ext x y
  simp only [conjSwap_apply, comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk,
    star_sum, star_mul']
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma IsSA.comp [DecidableEq n] {A B : 𝓜 n} (hA : IsSA A) (hB : IsSA B) :
    conjSwap (comp A B) = comp B A := by
  rw [conjSwap_comp, hA, hB]

lemma continuous_comp [DecidableEq n] :
    Continuous fun p : (𝓜 n) × (𝓜 n) => comp p.1 p.2 := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [comp_apply]
  fun_prop

lemma continuous_comp'' [DecidableEq n] {α : Type*} [TopologicalSpace α] {f g : α → 𝓜 n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => comp (f a) (g a) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [comp_apply]
  fun_prop

lemma continuous_ofChoi (A : Matrix n n ℂ) : Continuous fun C : 𝓜 n => ofChoi C A := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [ofChoi_apply]
  fun_prop

/-! ### Bounds for self-adjoint admissible maps -/

variable [DecidableEq n]

/-- A CP map `B` with `B(I) ⪯ I`. For self-adjoint `B` this is admissibility. -/
def Adm (B : 𝓜 n) : Prop := (1 - ofChoi B 1).PosSemidef

lemma isHermitian_ofChoi_one {B : 𝓜 n} (hB : B.PosSemidef) : (ofChoi B 1).IsHermitian := by
  classical
  exact (isPositiveMap_ofChoi hB 1 PosSemidef.one).isHermitian

/-- `tr B(vv^*) = ⟨v, B(I) v⟩` for self-adjoint positive `B`. -/
lemma trace_ofChoi_rankOne {B : 𝓜 n} (hB : B.PosSemidef) (hsa : IsSA B) (v : n → ℂ) :
    (ofChoi B (vecMulVec v (star v))).trace = star v ⬝ᵥ (ofChoi B 1 *ᵥ v) := by
  classical
  have h := ofChoi_adjoint B 1 (vecMulVec v (star v))
  rw [hsa, conjTranspose_one, Matrix.one_mul, (isHermitian_ofChoi_one hB).eq] at h
  rw [h, dotProduct_eq_trace, Matrix.trace_mul_comm]

lemma trace_ofChoi_rankOne_le {B : 𝓜 n} (hB : B.PosSemidef) (hsa : IsSA B) (hadm : Adm B)
    (v : n → ℂ) : (ofChoi B (vecMulVec v (star v))).trace.re ≤ nsq v := by
  classical
  rw [trace_ofChoi_rankOne hB hsa]
  have := hadm.re_dotProduct_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at this
  have h2 := congrArg Complex.re (nsq_eq v)
  rw [Complex.ofReal_re] at h2
  simp only [ip] at h2
  linarith

omit [DecidableEq n] in
lemma sum_nsq_gram {b : n → n → ℂ} : ∑ i, nsq (b i) =
    (∑ i, vecMulVec (b i) (star (b i))).trace.re := by
  simp only [Matrix.trace_sum, trace_vecMulVec', Complex.re_sum, Complex.ofReal_re]

/-- **`N(XB) ≤ N(X)`** for self-adjoint admissible `B` (quadratic-form version). -/
lemma ovC_comp_right_le {A B : 𝓜 n} (hA : 0 ≤ Nc A) (hB : B.PosSemidef) (hsa : IsSA B)
    (hadm : Adm B) (u v : n → ℂ) : (ovC (comp A B) u v).re ≤ Nc A * nsq u * nsq v := by
  classical
  obtain ⟨w, hw⟩ := psd_gram (isPositiveMap_ofChoi hB _ (posSemidef_vecMulVec_self_star v))
  have htr := trace_ofChoi_rankOne_le hB hsa hadm v
  rw [hw, ← sum_nsq_gram] at htr
  rw [ovC_eq_map, ofChoi_comp, LinearMap.comp_apply, hw, map_sum, sum_mulVec, dotProduct_sum,
    Complex.re_sum]
  calc ∑ i, (star u ⬝ᵥ (ofChoi A (vecMulVec (w i) (star (w i))) *ᵥ u)).re
      = ∑ i, (ovC A u (w i)).re := by simp only [ovC_eq_map]
    _ ≤ ∑ i, Nc A * nsq u * nsq (w i) := sum_le_sum fun i _ => ovC_le_Nc A u (w i)
    _ = Nc A * nsq u * ∑ i, nsq (w i) := by rw [Finset.mul_sum]
    _ ≤ Nc A * nsq u * nsq v :=
        mul_le_mul_of_nonneg_left htr (mul_nonneg hA (nsq_nonneg u))

/-- **`N(BX) ≤ N(X)`** for self-adjoint admissible `B` (quadratic-form version). -/
lemma ovC_comp_left_le {A B : 𝓜 n} (hA : 0 ≤ Nc A) (hB : B.PosSemidef) (hsa : IsSA B)
    (hadm : Adm B) (u v : n → ℂ) : (ovC (comp B A) u v).re ≤ Nc A * nsq u * nsq v := by
  classical
  have hP := isPositiveMap_ofChoi hB _ (posSemidef_vecMulVec_self_star u)
  obtain ⟨w, hw⟩ := psd_gram hP
  have htr := trace_ofChoi_rankOne_le hB hsa hadm u
  rw [hw, ← sum_nsq_gram] at htr
  have key : ovC (comp B A) u v = ∑ i, ovC A (w i) v := by
    rw [ovC_eq_map, ofChoi_comp, LinearMap.comp_apply, dotProduct_eq_trace]
    have h := ofChoi_adjoint B (vecMulVec u (star u)) (ofChoi A (vecMulVec v (star v)))
    rw [(posSemidef_vecMulVec_self_star u).isHermitian.eq, hsa, hP.isHermitian.eq, hw] at h
    rw [h, Matrix.sum_mul, Matrix.trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ovC_eq_map, dotProduct_eq_trace]
  rw [key, Complex.re_sum]
  calc ∑ i, (ovC A (w i) v).re ≤ ∑ i, Nc A * nsq (w i) * nsq v :=
        sum_le_sum fun i _ => ovC_le_Nc A (w i) v
    _ = Nc A * nsq v * ∑ i, nsq (w i) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ Nc A * nsq v * nsq u := mul_le_mul_of_nonneg_left htr (mul_nonneg hA (nsq_nonneg v))
    _ = Nc A * nsq u * nsq v := by ring

lemma Nc_comp_right [Nonempty n] {A B : 𝓜 n} (hA : 0 ≤ Nc A) (hB : B.PosSemidef)
    (hsa : IsSA B) (hadm : Adm B) : Nc (comp A B) ≤ Nc A :=
  Nc_le fun u v hu hv => by simpa [hu, hv] using ovC_comp_right_le hA hB hsa hadm u v

lemma Nc_comp_left [Nonempty n] {A B : 𝓜 n} (hA : 0 ≤ Nc A) (hB : B.PosSemidef)
    (hsa : IsSA B) (hadm : Adm B) : Nc (comp B A) ≤ Nc A :=
  Nc_le fun u v hu hv => by simpa [hu, hv] using ovC_comp_left_le hA hB hsa hadm u v

/-- **`N(B) ≤ 1`** for self-adjoint admissible `B`. -/
lemma Nc_le_one [Nonempty n] {B : 𝓜 n} (hB : B.PosSemidef) (hsa : IsSA B) (hadm : Adm B) :
    Nc B ≤ 1 :=
  Nc_le fun u v hu hv => by
    classical
    rw [ovC_eq_map]
    refine (qf_le_trace (isPositiveMap_ofChoi hB _ (posSemidef_vecMulVec_self_star v)) u).trans ?_
    rw [hu, one_mul, ← hv]
    exact trace_ofChoi_rankOne_le hB hsa hadm v


/-! ### Scaling to admissible maps, `Ω`, and the mass -/

omit [DecidableEq n] in
lemma psd_of_re_nonneg {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) : M.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr ⟨hM, fun x => Complex.nonneg_iff.mpr
    ⟨h x, (hM.im_star_dotProduct_mulVec_self x).symm⟩⟩

omit [Fintype n] [DecidableEq n] in
lemma real_smul_eq' (r : ℝ) (M : 𝓜 n) : r • M = (r : ℂ) • M := by
  ext; simp [Complex.real_smul]

/-- Every positive self-adjoint `Γ` has an admissible positive multiple. -/
lemma exists_adm_smul {Γ : 𝓜 n} (hΓ : Γ.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ Adm ((c : ℂ) • Γ) := by
  set X := ofChoi Γ 1
  have hX : X.PosSemidef := isPositiveMap_ofChoi hΓ 1 PosSemidef.one
  have ht : 0 ≤ X.trace.re := by
    have := hX.trace_nonneg; exact (Complex.nonneg_iff.mp this).1
  refine ⟨1 / (1 + X.trace.re), by positivity, ?_⟩
  unfold Adm
  rw [ofChoi_smul, LinearMap.smul_apply]
  have hc0 : (0 : ℂ) ≤ ((1 / (1 + X.trace.re) : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ 1 / (1 + X.trace.re) := by positivity
    exact_mod_cast this
  refine psd_of_re_nonneg (isHermitian_one.sub (hX.smul hc0).isHermitian) fun x => ?_
  have hq := qf_le_trace hX x
  rw [sub_mulVec, one_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul]
  have h2 := congrArg Complex.re (nsq_eq x)
  rw [Complex.ofReal_re] at h2
  simp only [ip] at h2
  rw [← h2]
  have hn := nsq_nonneg x
  have hc : 1 / (1 + X.trace.re) * X.trace.re ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have : 1 / (1 + X.trace.re) * (star x ⬝ᵥ (X *ᵥ x)).re ≤ nsq x :=
    calc 1 / (1 + X.trace.re) * (star x ⬝ᵥ (X *ᵥ x)).re
        ≤ 1 / (1 + X.trace.re) * (nsq x * X.trace.re) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (1 / (1 + X.trace.re) * X.trace.re) * nsq x := by ring
      _ ≤ 1 * nsq x := mul_le_mul_of_nonneg_right hc hn
      _ = nsq x := one_mul _
  linarith

/-- The Choi matrix `I/n` of `Ω(A) = t(A) I`. -/
noncomputable def omegaC (n : Type*) [Fintype n] [DecidableEq n] : 𝓜 n :=
  (((1 / (Fintype.card n : ℝ)) : ℝ) : ℂ) • 1

lemma omegaC_posDef [Nonempty n] : (omegaC n).PosDef :=
  PosDef.one.smul (by
    have : (0 : ℝ) < 1 / (Fintype.card n : ℝ) := by positivity
    exact_mod_cast this)

lemma omegaC_psd : (omegaC n).PosSemidef :=
  PosSemidef.one.smul (by
    have : (0 : ℝ) ≤ 1 / (Fintype.card n : ℝ) := by positivity
    exact_mod_cast this)

lemma isSA_omegaC : IsSA (omegaC n) := isSA_one.smul _

lemma Nc_omegaC_le_one [Nonempty n] : Nc (omegaC n) ≤ 1 :=
  Nc_le fun u v hu hv => by
    have h := ovC_omega u v
    have e : ((1 / (Fintype.card n : ℝ) : ℝ) : ℂ) = 1 / (Fintype.card n : ℂ) := by push_cast; ring
    rw [omegaC, e, h, Complex.ofReal_re, hu, hv, one_mul, one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

/-- `m(X) = t(X(I))`. -/
noncomputable def mass (C : 𝓜 n) : ℝ := (ofChoi C 1).trace.re / Fintype.card n

lemma continuous_mass : Continuous (mass (n := n)) := by
  unfold mass
  exact ((Complex.continuous_re.comp
    ((continuous_id.matrix_trace).comp (continuous_ofChoi 1))).div_const _)

omit [DecidableEq n] in
lemma Nc_zero [Nonempty n] : Nc (0 : 𝓜 n) = 0 :=
  le_antisymm (Nc_le fun u v _ _ => by simp [ovC]) (Nc_nonneg PosSemidef.zero)

omit [Fintype n] [DecidableEq n] in
lemma isClosed_isSA [Finite n] : IsClosed {C : 𝓜 n | IsSA C} := by
  classical
  have := Fintype.ofFinite n
  exact isClosed_eq continuous_realStr continuous_id

lemma isClosed_unital : IsClosed {C : 𝓜 n | ofChoi C 1 = 1} :=
  isClosed_eq (continuous_ofChoi 1) continuous_const

/-! ### Theorem 2.1 -/

omit [Fintype n] [DecidableEq n] in
instance [Finite n] : FirstCountableTopology (𝓜 n) :=
  inferInstanceAs (FirstCountableTopology ((n × n) → (n × n) → ℂ))

section Theorem

variable [Nonempty n] (D : CompData n)

/-- `Y(Φ) = 𝓛(ΦTΦ)`. -/
noncomputable def Yof (Φ : 𝓜 n) : 𝓜 n := D.L (comp (comp Φ D.T) Φ)

omit [Nonempty n] in
lemma continuous_L : Continuous D.L := by
  have : FiniteDimensional ℝ (𝓜 n) := Module.Finite.matrix
  exact D.L.continuous_of_finiteDimensional

omit [Nonempty n] in
lemma continuous_Yof : Continuous (Yof D) := by
  have hL : Continuous D.L := continuous_L D
  have h1 : Continuous fun Φ : 𝓜 n => comp Φ D.T :=
    continuous_comp'' continuous_id continuous_const
  exact hL.comp (continuous_comp'' h1 continuous_id)

/-- `T` is admissible, by (i) at `I`. -/
lemma T_adm : Adm D.T := by
  have := D.hT 1 PosSemidef.one
  rwa [D.V0_one, D.V0adj_one] at this

/-- The data of Theorem 2.1 on the domain `𝒦`. -/
structure KHyp (K : Set (𝓜 n)) : Prop where
  psd : ∀ Φ ∈ K, Φ.PosSemidef
  sa : ∀ Φ ∈ K, IsSA Φ
  unital : ∀ Φ ∈ K, ofChoi Φ 1 = 1

lemma KHyp.adm {K : Set (𝓜 n)} (h : KHyp K) {Φ : 𝓜 n} (hΦ : Φ ∈ K) : Adm Φ := by
  unfold Adm; rw [h.unital Φ hΦ, sub_self]; exact PosSemidef.zero

lemma KHyp.closureHyp {K : Set (𝓜 n)} (h : KHyp K) : KHyp (closure K) where
  psd := fun _ hΦ => closure_minimal (fun Φ h' => h.psd Φ h') isClosed_setOfPred_posSemidef hΦ
  sa := fun _ hΦ => closure_minimal (fun Φ h' => h.sa Φ h') isClosed_isSA hΦ
  unital := fun _ hΦ => closure_minimal (fun Φ h' => h.unital Φ h') isClosed_unital hΦ

lemma KHyp.isCompact_closure {K : Set (𝓜 n)} (h : KHyp K) : IsCompact (closure K) :=
  (isCompact_psd_Nc_le 1).of_isClosed_subset isClosed_closure fun Φ hΦ =>
    ⟨h.closureHyp.psd Φ hΦ,
      Nc_le_one (h.closureHyp.psd Φ hΦ) (h.closureHyp.sa Φ hΦ) (h.closureHyp.adm hΦ)⟩

/-- **Condition (ii) extends to the closure**, taking a convergent subsequence of the
majorants `Z`. -/
lemma hii_closure {K : Set (𝓜 n)} (hK : KHyp K)
    (hii : ∀ Φ ∈ K, 11 / 12 ≤ mass (Yof D Φ) ∧
      ∃ Z ∈ closure K, (Z - Yof D Φ).PosSemidef) :
    ∀ Φ ∈ closure K, 11 / 12 ≤ mass (Yof D Φ) ∧
      ∃ Z ∈ closure K, (Z - Yof D Φ).PosSemidef := by
  intro Φ hΦ
  refine ⟨closure_minimal (s := K) (t := {Φ | 11 / 12 ≤ mass (Yof D Φ)})
    (fun Ψ hΨ => (hii Ψ hΨ).1)
    (isClosed_le continuous_const (continuous_mass.comp (continuous_Yof D))) hΦ, ?_⟩
  obtain ⟨φ, hφK, hφ⟩ := mem_closure_iff_seq_limit.mp hΦ
  choose Z hZK hZ using fun k => (hii (φ k) (hφK k)).2
  obtain ⟨Z₀, hZ₀, ψ, hψ, hlim⟩ := hK.isCompact_closure.tendsto_subseq hZK
  refine ⟨Z₀, hZ₀, ?_⟩
  have ht : Tendsto (fun k => Z (ψ k) - Yof D (φ (ψ k))) atTop (𝓝 (Z₀ - Yof D Φ)) :=
    hlim.sub (((continuous_Yof D).tendsto Φ).comp (hφ.comp hψ.tendsto_atTop))
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht (Eventually.of_forall fun k => hZ (ψ k))

/-- **The contraction constant.** If the theorem fails, `N(𝓛Γ) ≤ λ N(Γ)` on all self-adjoint CP
maps for some `0 ≤ λ < 1/2`: every such map scales to an admissible one, and the slice `N = 1`
is compact. -/
lemma exists_lam
    (hfail : ∀ Γ : 𝓜 n, Γ.PosSemidef → IsSA Γ → Adm Γ → Γ ≠ 0 → Nc (D.L Γ) < Nc Γ / 2) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 / 2 ∧
      ∀ Γ : 𝓜 n, Γ.PosSemidef → IsSA Γ → Nc (D.L Γ) ≤ lam * Nc Γ := by
  have hL : Continuous D.L := continuous_L D
  set S : Set (𝓜 n) := {Γ | Γ.PosSemidef ∧ IsSA Γ ∧ Nc Γ = 1}
  have hSc : IsClosed S := by
    have := ((isClosed_setOfPred_posSemidef (n := n × n) (R := ℂ)).inter
      (isClosed_isSA (n := n))).inter
      (isClosed_eq (continuous_Nc (n := n)) (continuous_const (y := (1 : ℝ))))
    convert this using 1
    ext Γ
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hS : IsCompact S := (isCompact_psd_Nc_le 1).of_isClosed_subset hSc
    fun Γ h => ⟨h.1, h.2.2.le⟩
  -- every point of the slice has `N(𝓛Γ) < 1/2`
  have hlt : ∀ Γ ∈ S, Nc (D.L Γ) < 1 / 2 := by
    rintro Γ ⟨hp, hsa, hN⟩
    obtain ⟨c, hc, hadm⟩ := exists_adm_smul hp
    have hne : (c : ℂ) • Γ ≠ 0 := by
      intro h0
      have := congrArg Nc h0
      rw [Nc_smul hc, hN, Nc_zero] at this
      linarith
    have := hfail _ (hp.smul (by exact_mod_cast hc.le)) (hsa.smul c) hadm hne
    rw [← real_smul_eq', map_smul, real_smul_eq', Nc_smul hc, real_smul_eq', Nc_smul hc,
      hN] at this
    nlinarith
  -- scaling into the slice
  have hscale : ∀ lam : ℝ, 0 ≤ lam → (∀ Γ ∈ S, Nc (D.L Γ) ≤ lam) →
      ∀ Γ : 𝓜 n, Γ.PosSemidef → IsSA Γ → Nc (D.L Γ) ≤ lam * Nc Γ := by
    intro lam hl hS' Γ hp hsa
    by_cases h0 : Γ = 0
    · rw [h0, map_zero, Nc_zero]; simp
    have hpos : 0 < Nc Γ := lt_of_le_of_ne (Nc_nonneg hp)
      (fun h => h0 (eq_zero_of_Nc_le_zero hp h.symm.le))
    have hmem : (((Nc Γ)⁻¹ : ℝ) : ℂ) • Γ ∈ S :=
      ⟨hp.smul (by exact_mod_cast (inv_pos.mpr hpos).le), hsa.smul _,
        by rw [Nc_smul (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
    have := hS' _ hmem
    rw [← real_smul_eq', map_smul, real_smul_eq', Nc_smul (inv_pos.mpr hpos)] at this
    rw [← div_le_iff₀ hpos, div_eq_inv_mul]
    exact this
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, le_rfl, by norm_num, hscale 0 le_rfl fun Γ hΓ => ?_⟩
    rw [hE] at hΓ; exact hΓ.elim
  obtain ⟨Γ₀, hΓ₀, hmax⟩ := hS.exists_isMaxOn hne (continuous_Nc.comp hL).continuousOn
  refine ⟨max (Nc (D.L Γ₀)) 0, le_max_right _ _, max_lt (hlt Γ₀ hΓ₀) (by norm_num),
    hscale _ (le_max_right _ _) fun Γ hΓ => (hmax hΓ).trans (le_max_left _ _)⟩


/-! ### The pair domain -/

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma isSA_real_smul {C : 𝓜 n} (h : IsSA C) (a : ℝ) : IsSA (a • C) := by
  rw [real_smul_eq']; exact h.smul a

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma psd_real_smul {C : 𝓜 n} (h : C.PosSemidef) {a : ℝ} (ha : 0 ≤ a) : (a • C).PosSemidef := by
  rw [real_smul_eq']; exact h.smul (by exact_mod_cast ha)

omit [DecidableEq n] in
lemma Nc_real_smul_le {a : ℝ} (ha : 0 ≤ a) (C : 𝓜 n) : Nc (a • C) ≤ a * Nc C := by
  rw [real_smul_eq']; exact Nc_smul_le ha C

/-- **The domain** of Section 2.1: pairs `x = (Φ, R)` with `Φ ∈ 𝒦`, `R = R^*`, `Φ + Ω ⪯_cp R`
and `N(R) ≤ B`. -/
def Dom (K : Set (𝓜 n)) (B : ℝ) : Set ((𝓜 n) × (𝓜 n)) :=
  {p | p.1 ∈ K ∧ IsSA p.2 ∧ (p.2 - p.1 - omegaC n).PosSemidef ∧ Nc p.2 ≤ B}

omit [Nonempty n] in
lemma Dom.sub_psd {K : Set (𝓜 n)} {B : ℝ} {p : (𝓜 n) × (𝓜 n)}
    (hp : p ∈ Dom K B) : (p.2 - p.1).PosSemidef := by
  have := hp.2.2.1.add (omegaC_psd (n := n))
  rwa [sub_add_cancel] at this

omit [Nonempty n] in
lemma Dom.psd {K : Set (𝓜 n)} (hK : KHyp K) {B : ℝ} {p : (𝓜 n) × (𝓜 n)}
    (hp : p ∈ Dom K B) : p.2.PosSemidef := by
  have := (Dom.sub_psd hp).add (hK.psd _ hp.1)
  rwa [sub_add_cancel] at this

/-- The reference map makes `C_R` positive definite even if `C_Φ` is singular. -/
lemma Dom.valid {K : Set (𝓜 n)} (hK : KHyp K) {B : ℝ} {p : (𝓜 n) × (𝓜 n)}
    (hp : p ∈ Dom K B) : Valid p := by
  have hpd : (p.2 - p.1 - omegaC n + p.1 + omegaC n).PosDef :=
    PosDef.posSemidef_add (hp.2.2.1.add (hK.psd _ hp.1)) omegaC_posDef
  have e : p.2 - p.1 - omegaC n + p.1 + omegaC n = p.2 := by abel
  rw [e] at hpd
  exact ⟨⟨hK.psd _ hp.1, hK.sa _ hp.1, hpd, hp.2.1⟩, hK.unital _ hp.1⟩

lemma Dom.convex {K : Set (𝓜 n)} (hconv : Convex ℝ K) (B : ℝ) : Convex ℝ (Dom K B) := by
  classical
  intro p hp q hq a b ha hb hab
  have e : (a • p + b • q).2 - (a • p + b • q).1 - omegaC n =
      a • (p.2 - p.1 - omegaC n) + b • (q.2 - q.1 - omegaC n) := by
    have hΩ : omegaC n = a • omegaC n + b • omegaC n := by rw [← add_smul, hab, one_smul]
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_sub]
    conv_lhs => rw [hΩ]
    abel
  refine ⟨hconv hp.1 hq.1 ha hb hab, ?_, ?_, ?_⟩
  · exact (isSA_real_smul hp.2.1 a).add (isSA_real_smul hq.2.1 b)
  · rw [e]; exact (psd_real_smul hp.2.2.1 ha).add (psd_real_smul hq.2.2.1 hb)
  · calc Nc (a • p.2 + b • q.2) ≤ Nc (a • p.2) + Nc (b • q.2) := Nc_add_le _ _
      _ ≤ a * Nc p.2 + b * Nc q.2 := add_le_add (Nc_real_smul_le ha _) (Nc_real_smul_le hb _)
      _ ≤ a * B + b * B :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2.2 hb)
      _ = B := by rw [← add_mul, hab, one_mul]

omit [Nonempty n] in
/-- The domain is compact (closed, and bounded by the trace bound). -/
lemma Dom.isCompact {K : Set (𝓜 n)} (hK : KHyp K) (hKc : IsCompact K) (hKcl : IsClosed K)
    (B : ℝ) : IsCompact (Dom K B) := by
  have hcl : IsClosed (Dom K B) := by
    have := (((hKcl.preimage continuous_fst).inter
      ((isClosed_isSA (n := n)).preimage continuous_snd)).inter
      ((isClosed_setOfPred_posSemidef (n := n × n) (R := ℂ)).preimage
        ((continuous_snd.sub continuous_fst).sub (continuous_const (y := omegaC n))))).inter
      (isClosed_le ((continuous_Nc (n := n)).comp continuous_snd) (continuous_const (y := B)))
    convert this using 1
    ext p
    simp only [Dom, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc,
      Pi.sub_apply, Function.comp_apply]
  exact (hKc.prod (isCompact_psd_Nc_le B)).of_isClosed_subset hcl fun p hp =>
    ⟨hp.1, Dom.psd hK hp, hp.2.2.2⟩

/-! ### The theorem -/

/-- **Theorem 2.1 (`th:stability`, two-copy comparison).** Let `𝒦` be a nonempty convex set of
self-adjoint unital CP maps (`KHyp`) and `T` a self-adjoint CP map. Let `𝓛` be a positive
real-linear operation on Choi matrices sending self-adjoint CP maps to self-adjoint maps. Suppose
(i) (the fields `hT`, `hL` of `CompData`, for a positive bistochastic `V_0`) and
(ii) for every `Φ ∈ 𝒦`, `Y = 𝓛(ΦTΦ)` has `m(Y) ≥ 11/12` and `Y ⪯_cp Z` for some `Z ∈ 𝒦̄`.
Then some nonzero self-adjoint admissible CP map `Γ` satisfies `N(𝓛Γ) ≥ N(Γ)/2`.

For self-adjoint `Γ`, `Γ^*(I) = Γ(I)`, so admissibility is `Γ(I) ⪯ I` (`Adm`). -/
theorem stability (hTsa : IsSA D.T)
    (hLsa : ∀ Γ : 𝓜 n, Γ.PosSemidef → IsSA Γ → IsSA (D.L Γ))
    {K : Set (𝓜 n)} (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : KHyp K)
    (hii : ∀ Φ ∈ K, 11 / 12 ≤ mass (Yof D Φ) ∧ ∃ Z ∈ closure K, (Z - Yof D Φ).PosSemidef) :
    ∃ Γ : 𝓜 n, Γ.PosSemidef ∧ IsSA Γ ∧ Adm Γ ∧ Γ ≠ 0 ∧ Nc Γ / 2 ≤ Nc (D.L Γ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨lam, hl0, hl, hlam⟩ := exists_lam D fun Γ h1 h2 h3 h4 => hcon Γ h1 h2 h3 h4
  set B := 2 / (1 - 2 * lam)
  have hKc := hK.closureHyp
  have hii' := hii_closure D hK hii
  -- the domain is nonempty: `R = Φ + Ω`
  obtain ⟨Φ₀, hΦ₀⟩ := hne
  have hΦ₀c : Φ₀ ∈ closure K := subset_closure hΦ₀
  have hXne : (Dom (closure K) B).Nonempty := by
    refine ⟨(Φ₀, Φ₀ + omegaC n), hΦ₀c, (hKc.sa _ hΦ₀c).add isSA_omegaC, ?_, ?_⟩
    · simp only [add_sub_cancel_left, sub_self]; exact PosSemidef.zero
    · exact (Nc_add_le _ _).trans (Choi.start_feasible hl0 hl
        (Nc_le_one (hKc.psd _ hΦ₀c) (hKc.sa _ hΦ₀c) (hKc.adm hΦ₀c)) Nc_omegaC_le_one)
  -- the minimax pair
  obtain ⟨x, hxX, hmin⟩ := exists_minimax_pair hXne (Dom.convex hconv.closure B)
    (Dom.isCompact hKc hK.isCompact_closure isClosed_closure B) fun z hz => Dom.valid hKc hz
  have hval := Dom.valid hKc hxX
  have hRp := Dom.psd hKc hxX
  have hRΦ := Dom.sub_psd hxX
  obtain ⟨Φ, R⟩ := x
  obtain ⟨hΦK, hRsa, -, hNR⟩ := hxX
  simp only at hΦK hRsa hNR hRp hRΦ
  obtain ⟨hmY, Z, hZK, hZY⟩ := hii' Φ hΦK
  have hΦp := hKc.psd Φ hΦK
  have hΦsa := hKc.sa Φ hΦK
  have hΦadm := hKc.adm hΦK
  have hTadm := T_adm D
  set T := D.T
  -- `D_R = RTΦ + ΦTR` is a self-adjoint CP map
  set DR := comp (comp R T) Φ + comp (comp Φ T) R
  have hDRp : DR.PosSemidef :=
    (comp_posSemidef (comp_posSemidef hRp D.T_psd) hΦp).add
      (comp_posSemidef (comp_posSemidef hΦp D.T_psd) hRp)
  have e1 : conjSwap (comp (comp R T) Φ) = comp (comp Φ T) R := by
    rw [conjSwap_comp, conjSwap_comp, hΦsa, hRsa, hTsa, comp_assoc]
  have e2 : conjSwap (comp (comp Φ T) R) = comp (comp R T) Φ := by
    rw [conjSwap_comp, conjSwap_comp, hΦsa, hRsa, hTsa, comp_assoc]
  have hDRsa : IsSA DR := by
    unfold IsSA; rw [conjSwap_add, e1, e2, add_comm]
  have hΦTΦp : (comp (comp Φ T) Φ).PosSemidef :=
    comp_posSemidef (comp_posSemidef hΦp D.T_psd) hΦp
  have hΦTΦsa : IsSA (comp (comp Φ T) Φ) := by
    unfold IsSA; rw [conjSwap_comp, conjSwap_comp, hΦsa, hTsa, comp_assoc]
  have hYp : (Yof D Φ).PosSemidef := D.L_pos _ hΦTΦp
  have hYsa : IsSA (Yof D Φ) := hLsa _ hΦTΦp hΦTΦsa
  -- the competitor `z = (Z, Q)`, `Q = 𝓛(D_R) + Θ + Ω`
  set Θ := Z - Yof D Φ
  set Q := D.L DR + Θ + omegaC n
  have hZp := hKc.psd Z hZK
  have hNZ : Nc Z ≤ 1 := Nc_le_one hZp (hKc.sa Z hZK) (hKc.adm hZK)
  have hNΘ : Nc Θ ≤ 1 := (Nc_mono (by simp only [Θ, sub_sub_cancel]; exact hYp)).trans hNZ
  have hN1 : Nc (comp (comp R T) Φ) ≤ B :=
    ((Nc_comp_right (Nc_nonneg (comp_posSemidef hRp D.T_psd)) hΦp hΦsa hΦadm).trans
      (Nc_comp_right (Nc_nonneg hRp) D.T_psd hTsa hTadm)).trans hNR
  have hN2 : Nc (comp (comp Φ T) R) ≤ B := by
    rw [comp_assoc]
    exact ((Nc_comp_left (Nc_nonneg (comp_posSemidef D.T_psd hRp)) hΦp hΦsa hΦadm).trans
      (Nc_comp_left (Nc_nonneg hRp) D.T_psd hTsa hTadm)).trans hNR
  have hNQ : Nc Q ≤ B := by
    refine Choi.feasible_bound hl0 hl ?_ hN1 hN2
    calc Nc Q ≤ Nc (D.L DR) + Nc Θ + Nc (omegaC n) :=
          (Nc_add_le _ _).trans (add_le_add_left (Nc_add_le _ _) _)
      _ ≤ lam * Nc DR + 1 + 1 := add_le_add (add_le_add (hlam DR hDRp hDRsa) hNΘ)
          Nc_omegaC_le_one
      _ ≤ lam * (Nc (comp (comp R T) Φ) + Nc (comp (comp Φ T) R)) + 2 := by
          have := mul_le_mul_of_nonneg_left (Nc_add_le (comp (comp R T) Φ)
            (comp (comp Φ T) R)) hl0
          linarith
  have hQ1 : (Q - Z - omegaC n).PosSemidef := by
    have e : Q - Z - omegaC n = D.L (comp (comp R T) Φ + comp (comp Φ T) (R - Φ)) := by
      simp only [Q, Θ, DR, Yof, comp_sub_right, map_add, map_sub]
      abel
    rw [e]
    exact D.L_pos _ ((comp_posSemidef (comp_posSemidef hRp D.T_psd) hΦp).add
      (comp_posSemidef (comp_posSemidef hΦp D.T_psd) hRΦ))
  have hzX : (Z, Q) ∈ Dom (closure K) B :=
    ⟨hZK, ((hLsa _ hDRp hDRsa).add ((hKc.sa Z hZK).sub hYsa)).add isSA_omegaC, hQ1, hNQ⟩
  -- the competing pair wins
  have hQ' : (Q - D.L DR).PosSemidef := by
    have e : Q - D.L DR = Θ + omegaC n := by simp only [Q]; abel
    rw [e]; exact hZY.add (omegaC_psd (n := n))
  have hwin := (competing_pair D hval.1 hval.2 hZY hQ').1 hmY
  have := hmin (Z, Q) hzX
  linarith

end Theorem

end Papers.LowTotalDegree.ChoiMap
