module

public import Papers.LowTotalDegree.ChoiMap
import Mathlib.Tactic

/-!
# The score in spectral coordinates, and `u(x,y) + u(y,x) = 1` (`label-free-final`, §2.1)

Source: revised `label-free-final.tex`, Section 2.1 ("Coordinates determined by the pair",
"The score").

A pair `x = (Φ, R)` has coordinates `V : E → 𝓗` and `D ≻ 0` on `E`. In an eigenbasis `(e_i)` of
`D`, with `D e_i = d_i e_i` and `v_i = V e_i`, these are a finite family of vectors `v_i ∈ 𝓗`
and positive numbers `d_i`. Then `C_Φ = V V^* = ∑_i |v_i⟩⟨v_i|`, and for a real function `f`,
`V f(D) V^* = ∑_i f(d_i) |v_i⟩⟨v_i|`. The source requires that these represent self-adjoint maps
("They respect the real structure"); this is the field `sa` of `Coord`.

The joint functional calculus of `D₁ = D ⊗ I` and `D'₂ = I ⊗ D'` is diagonal in the product
basis, so
`𝓕(x,y) = (V ⊗ W) D₁/(D₁ + D'₂) (V ⊗ W)^* = ∑_{ij} d_i/(d_i + d'_j) |v_i⟩⟨v_i| ⊗ |w_j⟩⟨w_j|`
and `u(x,y) = ℓ(𝓕(x,y))` is `sscore x y` below.

## Main results

* `ell_kron_isSA` — `ℓ(C_P ⊗ C_Q) = t(P(I) Q(I))` when `Q` is self-adjoint.
* `sscore_add_sscore` — **`u(x,y) + u(y,x) = t(Φ(I)Φ'(I)) = 1`** for unital `Φ`, `Φ'`.
  As in the source, the joint functional calculus expands into products of self-adjoint maps,
  namely the spectral atoms `V 1_{\{s\}}(D) V^*`, and `ℓ` is symmetric on those.
* `sscore_self` — `u(x,x) = 1/2`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral coordinates `(v_i, d_i)` of a pair. -/
structure Coord (n ι : Type*) [Fintype n] [DecidableEq n] [Fintype ι] where
  /-- The columns `v_i = V e_i ∈ 𝓗`. -/
  v : ι → n × n → ℂ
  /-- The eigenvalues of `D`. -/
  d : ι → ℝ
  d_pos : ∀ i, 0 < d i
  /-- `V f(D) V^*` represents a self-adjoint map for every real `f`. -/
  sa : ∀ f : ℝ → ℝ, IsSA (∑ i, ((f (d i) : ℝ) : ℂ) • vecMulVec (v i) (star (v i)))

namespace Coord

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rank-one atom `|v_i⟩⟨v_i|`. -/
def atom (x : Coord n ι) (i : ι) : Matrix (n × n) (n × n) ℂ := vecMulVec (x.v i) (star (x.v i))

/-- `C_Φ = V V^*`. -/
def phi (x : Coord n ι) : Matrix (n × n) (n × n) ℂ := ∑ i, x.atom i

/-- `V f(D) V^*`. -/
noncomputable def fcalc (x : Coord n ι) (f : ℝ → ℝ) : Matrix (n × n) (n × n) ℂ :=
  ∑ i, ((f (x.d i) : ℝ) : ℂ) • x.atom i

lemma isSA_fcalc (x : Coord n ι) (f : ℝ → ℝ) : IsSA (x.fcalc f) := x.sa f

lemma atom_isHermitian (x : Coord n ι) (i : ι) : (x.atom i).IsHermitian := by
  unfold atom
  ext a b
  simp [vecMulVec_apply, mul_comm]

lemma phi_eq_fcalc (x : Coord n ι) : x.phi = x.fcalc fun _ => 1 := by
  simp [phi, fcalc]

lemma isSA_phi (x : Coord n ι) : IsSA x.phi := by
  rw [phi_eq_fcalc]; exact x.isSA_fcalc _

/-- `u(x,y) = ℓ(𝓕(x,y)) = ∑_{ij} d_i/(d_i + d'_j) ℓ(|v_i⟩⟨v_i| ⊗ |w_j⟩⟨w_j|)`. -/
noncomputable def sscore (x : Coord n ι) (y : Coord n κ) : ℝ :=
  ∑ i, ∑ j, x.d i / (x.d i + y.d j) * ell (x.atom i ⊗ₖ y.atom j)

end Coord

/-! ### `ℓ` on products of self-adjoint maps -/

/-- The bilinear form `(C, D) ↦ t(C(I) D(I))`. -/
noncomputable def tpair (C D : Matrix (n × n) (n × n) ℂ) : ℝ :=
  (ofChoi C 1 * ofChoi D 1).trace.re / Fintype.card n

lemma tpair_comm (C D : Matrix (n × n) (n × n) ℂ) : tpair C D = tpair D C := by
  unfold tpair; rw [Matrix.trace_mul_comm]

lemma tpair_sum_left {ι : Type*} (s : Finset ι) (C : ι → Matrix (n × n) (n × n) ℂ)
    (D : Matrix (n × n) (n × n) ℂ) : tpair (∑ i ∈ s, C i) D = ∑ i ∈ s, tpair (C i) D := by
  unfold tpair
  rw [ofChoi_sum, LinearMap.sum_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Finset.sum_div]

lemma tpair_sum_right {ι : Type*} (s : Finset ι) (C : Matrix (n × n) (n × n) ℂ)
    (D : ι → Matrix (n × n) (n × n) ℂ) : tpair C (∑ i ∈ s, D i) = ∑ i ∈ s, tpair C (D i) := by
  rw [tpair_comm, tpair_sum_left]
  exact sum_congr rfl fun _ _ => tpair_comm _ _

/-- `ℓ(C_P ⊗ C_Q) = t(P(I) Q(I))` when `Q` is self-adjoint. -/
lemma ell_kron_isSA (C D : Matrix (n × n) (n × n) ℂ) (hD : D.IsHermitian) (hsa : IsSA D) :
    ell (C ⊗ₖ D) = tpair C D := by
  rw [ell_kron C D hD, hsa]; rfl

lemma ell_add (H K : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) :
    ell (H + K) = ell H + ell K := by
  unfold ell
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, add_div]

lemma ell_zero : ell (0 : Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) = 0 := by
  simp [ell]

lemma ell_sum {ι : Type*} (s : Finset ι)
    (H : ι → Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ) :
    ell (∑ i ∈ s, H i) = ∑ i ∈ s, ell (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ell_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ell_add, ih]

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_finsum {ι : Type*} (s : Finset ι) {A : ι → Matrix (n × n) (n × n) ℂ}
    (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype n] [DecidableEq n] in
lemma kron_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix (n × n) (n × n) ℂ)
    (B : Matrix (n × n) (n × n) ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext x y; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype n] [DecidableEq n] in
lemma kron_sum_right {ι : Type*} (s : Finset ι) (A : Matrix (n × n) (n × n) ℂ)
    (B : ι → Matrix (n × n) (n × n) ℂ) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext x y; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Grouping a sum by the values of `d`. -/
lemma sum_group {ι β : Type*} [Fintype ι] [AddCommMonoid β] (d : ι → ℝ) (h : ℝ → ι → β) :
    ∑ i, h (d i) i = ∑ s ∈ univ.image d, ∑ i ∈ univ.filter (fun i => d i = s), h s i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := d) (t := univ.image d)
    (fun i _ => mem_image_of_mem d (mem_univ i))]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

namespace Coord

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The spectral atom `V 1_{\{s\}}(D) V^*`. -/
noncomputable def block (x : Coord n ι) (s : ℝ) : Matrix (n × n) (n × n) ℂ :=
  ∑ i ∈ univ.filter (fun i => x.d i = s), x.atom i

lemma block_eq_fcalc (x : Coord n ι) (s : ℝ) :
    x.block s = x.fcalc fun t => if t = s then 1 else 0 := by
  unfold block fcalc
  rw [Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x.d i = s <;> simp [h]

lemma isSA_block (x : Coord n ι) (s : ℝ) : IsSA (x.block s) := by
  rw [block_eq_fcalc]; exact x.isSA_fcalc _

lemma block_isHermitian (x : Coord n ι) (s : ℝ) : (x.block s).IsHermitian := by
  unfold block
  exact isHermitian_finsum _ fun i _ => x.atom_isHermitian i

lemma phi_eq_sum_block (x : Coord n ι) : x.phi = ∑ s ∈ univ.image x.d, x.block s := by
  unfold phi block
  exact sum_group x.d fun _ i => x.atom i

/-- **The score in blocks.** `u(x,y) = ∑_{s,t} s/(s+t) t(Φ_s(I) Φ'_t(I))`, over the spectral
values `s` of `D` and `t` of `D'`. -/
lemma sscore_eq_blocks (x : Coord n ι) (y : Coord n κ) :
    x.sscore y = ∑ s ∈ univ.image x.d, ∑ t ∈ univ.image y.d,
      s / (s + t) * tpair (x.block s) (y.block t) := by
  unfold sscore
  have hrow : ∀ i, ∑ j, x.d i / (x.d i + y.d j) * ell (x.atom i ⊗ₖ y.atom j) =
      ∑ t ∈ univ.image y.d, x.d i / (x.d i + t) * ell (x.atom i ⊗ₖ y.block t) := by
    intro i
    rw [sum_group y.d fun t j => x.d i / (x.d i + t) * ell (x.atom i ⊗ₖ y.atom j)]
    refine sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← ell_sum]
    congr 2
    unfold block
    rw [kron_sum_right]
  simp_rw [hrow]
  rw [sum_group x.d fun s i => ∑ t ∈ univ.image y.d, s / (s + t) * ell (x.atom i ⊗ₖ y.block t)]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, ← ell_sum, ← kron_sum_left,
    ell_kron_isSA _ _ (y.block_isHermitian t) (y.isSA_block t)]
  rfl

/-- **Antisymmetry of the score.** If `Φ(I) = Φ'(I) = I`, then `u(x,y) + u(y,x) = 1`. -/
theorem sscore_add_sscore (x : Coord n ι) (y : Coord n κ) [Nonempty n]
    (hx : ofChoi x.phi 1 = 1) (hy : ofChoi y.phi 1 = 1) :
    x.sscore y + y.sscore x = 1 := by
  rw [x.sscore_eq_blocks y, y.sscore_eq_blocks x, Finset.sum_comm (s := univ.image y.d)]
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ s ∈ univ.image x.d, ∀ t ∈ univ.image y.d,
      s / (s + t) * tpair (x.block s) (y.block t) + t / (t + s) * tpair (y.block t) (x.block s)
        = tpair (x.block s) (y.block t) := by
    intro s hs t ht
    obtain ⟨i, -, rfl⟩ := mem_image.mp hs
    obtain ⟨j, -, rfl⟩ := mem_image.mp ht
    have := x.d_pos i
    have := y.d_pos j
    rw [tpair_comm (y.block _)]
    field_simp
    ring
  rw [sum_congr rfl fun s hs => (Finset.sum_add_distrib).symm.trans
    (sum_congr rfl fun t ht => h1 s hs t ht)]
  simp_rw [← tpair_sum_right, ← tpair_sum_left, ← phi_eq_sum_block]
  unfold tpair
  rw [hx, hy, Matrix.one_mul, Matrix.trace_one]
  have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  simp only [Complex.natCast_re]
  field_simp

/-- `u(x,x) = 1/2`. -/
theorem sscore_self (x : Coord n ι) [Nonempty n] (hx : ofChoi x.phi 1 = 1) :
    x.sscore x = 1 / 2 := by
  have := x.sscore_add_sscore x hx hx
  linarith

end Coord

end Papers.LowTotalDegree.ChoiMap
