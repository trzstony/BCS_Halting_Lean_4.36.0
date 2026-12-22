module

public import Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSResidual
public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSCertificate
import Mathlib.Tactic

/-! Reserve a positive rational multiple of the identity before
approximating SOS roots. Density is used solely on a finite coefficient
space, and the residual is repaired by exact rational squares. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSApproximation

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GaussianRationalGroupAlgebra GaussianRationalSOSResidual
open MonoidAlgebra
open scoped ComplexGroupAlgebraStar BigOperators

variable {G : Type} [Group G]
variable {D : Type} [Fintype D]

/-- A finite square-root family with explicitly labeled monomials. -/
def root (S : Finset G) (a : D × S → ℂ) (d : D) : Alg G :=
  ∑ g : S, a (d, g) • ofGroup (g : G)

def evalGrams (S : Finset G) (a : D × S → ℂ) : Alg G :=
  ∑ d, gram (root S a d)

omit [Fintype D] in
theorem root_coeff (S : Finset G) (a : D × S → ℂ) (d : D) :
    root S a d = ∑ g : S, MonoidAlgebra.single (g : G) (a (d, g)) := by
  simp only [root, ofGroup, smul_of]

open scoped Classical in
theorem evalGrams_coeff (S : Finset G) (a : D × S → ℂ) (w : G) :
    (evalGrams S a).coeff w =
      ∑ d, ∑ g : S, ∑ h : S, if (g : G)⁻¹ * h = w then star (a (d, g)) * a (d, h) else 0 := by
  classical
  have he (d : D) : gram (root S a d) =
      ∑ g : S, ∑ h : S,
        MonoidAlgebra.single ((g : G)⁻¹ * h) (star (a (d, g)) * a (d, h)) := by
    rw [gram, root_coeff]
    let e : Alg G ≃+ Alg G := starAddEquiv
    change e (∑ g : S, MonoidAlgebra.single (g : G) (a (d, g))) * _ = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    change star (MonoidAlgebra.single (g : G) (a (d, g))) *
      MonoidAlgebra.single (h : G) (a (d, h)) = _
    rw [show star (MonoidAlgebra.single (g : G) (a (d, g))) =
      MonoidAlgebra.single (g : G)⁻¹ (star (a (d, g))) from involution_single _ _,
      MonoidAlgebra.single_mul_single]
  simp only [evalGrams, he]
  let e : Alg G →+ ℂ := (Finsupp.applyAddHom w).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change e (∑ _, ∑ _, ∑ _, _) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  change (MonoidAlgebra.single ((g : G)⁻¹ * h)
    (star (a (d, g)) * a (d, h))).coeff w = _
  rw [coeff_single, Finsupp.single_apply]

theorem evalGrams_star (S : Finset G) (a : D × S → ℂ) :
    star (evalGrams S a) = evalGrams S a := by
  let e : Alg G ≃+ Alg G := starAddEquiv
  change e (∑ d, gram (root S a d)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  change star (gram (root S a d)) = _
  rw [gram, star_mul, star_star]

theorem coeff_continuous (S : Finset G) (w : G) :
    Continuous (fun a : D × S → ℂ => (evalGrams S a).coeff w) := by
  classical
  simp_rw [evalGrams_coeff]
  apply continuous_finsetSum _ fun d _ => ?_
  apply continuous_finsetSum _ fun g _ => ?_
  apply continuous_finsetSum _ fun h _ => ?_
  by_cases hp : (g : G)⁻¹ * h = w
  · simp only [hp, ↓reduceIte]
    exact (continuous_star.comp (continuous_apply (d, g))).mul (continuous_apply (d, h))
  · simp only [hp, ↓reduceIte]
    exact continuous_const

def differenceSupport (S : Finset G) : Finset G := by
  classical
  exact (S ×ˢ S).image fun p => p.1⁻¹ * p.2

theorem coeff_outside (S : Finset G) (a : D × S → ℂ) {w : G}
    (hw : w ∉ differenceSupport S) : (evalGrams S a).coeff w = 0 := by
  classical
  rw [evalGrams_coeff]
  have h (g h : S) : (g : G)⁻¹ * h ≠ w := by
    intro he
    apply hw
    unfold differenceSupport
    exact Finset.mem_image.mpr ⟨(↑g, ↑h), Finset.mem_product.mpr ⟨g.prop, h.prop⟩, he⟩
  simp [h]

omit [Fintype D] [Group G] in
theorem dense_coefficients (S : Finset G) :
    DenseRange (fun a : D × S → Gaussian => fun p => embed (a p)) :=
  DenseRange.piMap fun _ => dense_embed

theorem approx_coeffs (S : Finset G) (a : D × S → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : D × S → Gaussian,
      ∀ g ∈ differenceSupport S,
        ‖(evalGrams S a).coeff g - (evalGrams S (fun p => embed (b p))).coeff g‖ < ε := by
  let distSum (v : D × S → ℂ) : ℝ :=
    ∑ g ∈ differenceSupport S, ‖(evalGrams S a).coeff g - (evalGrams S v).coeff g‖
  have hc : Continuous distSum := continuous_finsetSum _ fun g _ =>
    (continuous_const.sub (coeff_continuous S g)).norm
  have hOpen : IsOpen {v | distSum v < ε} := isOpen_lt hc continuous_const
  have hn : Set.Nonempty {v | distSum v < ε} := ⟨a, by simpa [distSum] using hε⟩
  obtain ⟨b, hb⟩ := (dense_coefficients (D := D) S).exists_mem_open hOpen hn
  refine ⟨b, fun g hg => ?_⟩
  exact (Finset.single_le_sum (fun g _ => norm_nonneg
    ((evalGrams S a).coeff g - (evalGrams S (fun p => embed (b p))).coeff g)) hg).trans_lt hb

omit [Fintype D] in
theorem rational_root (S : Finset G) (b : D × S → Gaussian) (d : D) :
    Rational (root S (fun p => embed (b p)) d) :=
  Rational.sum _ _ fun g _ => rational_smul_ofGroup (b (d, g)) (g : G)

theorem rational_evalGrams (S : Finset G) (b : D × S → Gaussian) :
    Rational (evalGrams S (fun p => embed (b p))) :=
  Rational.sum _ _ fun d _ => (rational_root S b d).star.mul (rational_root S b d)

theorem rationalSOS_evalGrams (S : Finset G) (b : D × S → Gaussian) :
    RationalSOS (evalGrams S (fun p => embed (b p))) :=
  sum_squares _ _ fun d _ => rational_root S b d

theorem sos_as_finite_grams (x : Alg G) (h : IsSOS x) :
    ∃ (n : ℕ) (S : Finset G) (a : Fin n × S → ℂ), evalGrams S a = x := by
  classical
  obtain ⟨l, hl, _⟩ := h
  let S := (Finset.univ : Finset (Fin l.length)).biUnion fun i => (l.get i).coeff.support
  let a : Fin l.length × S → ℂ := fun p => (l.get p.1).coeff p.2
  have hroot (i : Fin l.length) : root S a i = l.get i := by
    rw [root_coeff]
    change (∑ g : S, single (g : G) ((l.get i).coeff (g : G))) = _
    have hS : (l.get i).coeff.support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun j : Fin l.length => (l.get j).coeff.support)
        (Finset.mem_univ i)
    calc
      _ = ∑ g ∈ S, single g ((l.get i).coeff g) :=
        Finset.sum_coe_sort S (fun g : G => single g ((l.get i).coeff g))
      _ = l.get i := (Finset.sum_subset hS
        (fun g _ hg => by rw [Finsupp.notMem_support_iff.mp hg, single_zero])).symm.trans
        (MonoidAlgebra.sum_coeff_single _)
  refine ⟨l.length, S, a, ?_⟩
  rw [← hl]
  unfold evalGrams
  simp_rw [hroot]
  rw [← List.sum_ofFn]
  have hm := congrArg (List.map (gram (G := G))) (List.ofFn_get l)
  rw [List.map_ofFn] at hm
  exact congrArg List.sum hm

private theorem small_scale (N : ℕ) (δ : ℚ) (hδ : 0 < δ) :
    ∃ t : ℚ, 0 < t ∧ 2 * (N : ℚ) * t ^ 2 ≤ δ := by
  let t := min 1 (δ / (4 * ((N : ℚ) + 1)))
  have hd : (0 : ℚ) < 4 * ((N : ℚ) + 1) := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos hδ hd)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  refine ⟨t, ht, ?_⟩
  calc
    _ ≤ 2 * (N : ℚ) * t := by gcongr
    _ ≤ 2 * (N : ℚ) * (δ / (4 * ((N : ℚ) + 1))) := by
      gcongr
      exact min_le_right _ _
    _ ≤ δ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hδ, mul_nonneg (show 0 ≤ (N : ℚ) by positivity) hδ.le]

/-- Any rational Hermitian SOS element acquires an exactly certified rational
weighted SOS after adding a strictly positive rational scalar. -/
theorem rationalSOS_of_slack (x : Alg G) (hR : Rational x) (hx : IsSOS x)
    (δ : ℚ) (hδ : 0 < δ) : RationalSOS ((δ : ℝ) • (1 : Alg G) + x) := by
  classical
  obtain ⟨n, S, a, rfl⟩ := sos_as_finite_grams x hx
  let T := differenceSupport S
  obtain ⟨t, ht, hT⟩ := small_scale T.card δ hδ
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨b, hb⟩ := approx_coeffs S a ((t : ℝ) ^ 2) (sq_pos_of_pos htR)
  let ap := evalGrams S (fun p => embed (b p))
  let r := evalGrams S a - ap
  have hrR : Rational r := hR.sub (rational_evalGrams S b)
  have hrH : star r = r := by rw [star_sub, evalGrams_star, evalGrams_star]
  have hSupport : r.coeff.support ⊆ T := by
    intro g hg
    by_contra hn
    apply Finsupp.mem_support_iff.mp hg
    change (evalGrams S a - ap).coeff g = 0
    rw [coeff_sub, Finsupp.sub_apply, coeff_outside S a hn, coeff_outside S _ hn, sub_self]
  have hSmall (g : G) (hg : g ∈ T) : ‖r.coeff g‖ ≤ (t : ℝ) ^ 2 := by
    change ‖(evalGrams S a - ap).coeff g‖ ≤ _
    rw [coeff_sub, Finsupp.sub_apply]
    exact (hb g hg).le
  have h := (absorb r hrH hrR T hSupport δ t ht hT hSmall).add (rationalSOS_evalGrams S b)
  change RationalSOS (((δ : ℝ) • (1 : Alg G) + (evalGrams S a - ap)) + ap) at h
  rwa [add_assoc, sub_add_cancel] at h

end Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSApproximation
