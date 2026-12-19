module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSOrderUnit
public import Papers.LowTotalDegree.BCSHalting.GaussianRationalGroupAlgebra
import Mathlib.Tactic

/-! An explicit rational certificate for a sufficiently small Hermitian
rational perturbation of a positive rational scalar. We use nonnegative
rational weights on Gaussian-rational roots, equivalently a rational
positive Gram certificate. All coefficient identities are exact. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSResidual

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GaussianRationalGroupAlgebra
open MonoidAlgebra
open scoped ComplexGroupAlgebraStar BigOperators

variable {G : Type} [Group G]

def term (q : ℚ × Alg G) : Alg G := (q.1 : ℝ) • gram q.2

def RationalSOS (x : Alg G) : Prop :=
  ∃ l : List (ℚ × Alg G), (l.map term).sum = x ∧
    ∀ q ∈ l, 0 ≤ q.1 ∧ Rational q.2

theorem RationalSOS.add {x y : Alg G} (hx : RationalSOS x) (hy : RationalSOS y) :
    RationalSOS (x + y) := by
  obtain ⟨l, he, hl⟩ := hx
  obtain ⟨m, hf, hm⟩ := hy
  exact ⟨l ++ m, by simp [he, hf], fun q h =>
    (List.mem_append.mp h).elim (hl q) (hm q)⟩

theorem rational_square (q : Alg G) (hq : Rational q) : RationalSOS (gram q) := by
  exact ⟨[(1, q)], by simp [term], by simpa using hq⟩

theorem rational_scalar (r : ℚ) (hr : 0 ≤ r) : RationalSOS ((r : ℝ) • (1 : Alg G)) := by
  refine ⟨[(r, 1)], by simp [term, gram], ?_⟩
  rintro a ha
  cases List.mem_singleton.mp ha
  exact ⟨hr, rational_one⟩

theorem sum_squares {I : Type} (s : Finset I) (q : I → Alg G) (hq : ∀ i ∈ s, Rational (q i)) :
    RationalSOS (∑ i ∈ s, gram (q i)) := by
  refine ⟨s.toList.map (fun i => (1, q i)), ?_, ?_⟩
  · simp [term, Function.comp_def]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact ⟨by norm_num, hq i (Finset.mem_toList.mp hi)⟩

theorem gram_smul_real (c : ℝ) (x : Alg G) : gram (c • x) = c ^ 2 • gram x := by
  rw [gram, star_smul, star_trivial, smul_mul_smul_comm, ← pow_two, gram]

private theorem sum_of_coeff (x : Alg G) (S : Finset G)
    (hS : x.coeff.support ⊆ S) :
    (∑ g ∈ S, x.coeff g • ofGroup g) = x := by
  classical
  have h := MonoidAlgebra.sum_coeff_single x
  unfold Finsupp.sum at h
  simp only [ofGroup, smul_of]
  refine (Finset.sum_subset hS ?_).symm.trans h
  intro g _ hg
  rw [Finsupp.notMem_support_iff.mp hg, single_zero]

/-- For t>0, each Gaussian-rational coefficient contributes one explicit
group-element square with rational scalar budget t²(1+norm(q)). -/
theorem absorption_root (t : ℚ) (ht : t ≠ 0) (c : Gaussian) (g : G) :
    let q := (algebraMap ℚ Gaussian (1 / (t ^ 2))) * c
    gram ((t : ℝ) • (1 + embed q • ofGroup g)) =
      ((t ^ 2 * (1 + q.norm) : ℚ) : ℝ) • (1 : Alg G) +
        (embed c • ofGroup g + star (embed c • ofGroup g)) := by
  let q := (algebraMap ℚ Gaussian (1 / (t ^ 2))) * c
  have hq : embed q = (1 / ((t : ℂ) ^ 2)) * embed c := by
    simp [q]
  have hh : (t : ℝ) ^ 2 • (embed q • ofGroup g) = embed c • ofGroup g := by
    rw [← algebraMap_smul ℂ]
    change ((↑((t : ℝ) ^ 2) : ℂ)) • (embed q • ofGroup g) = _
    push_cast
    rw [smul_smul, hq]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hh : (t : ℂ) ^ 2 * (1 / ((t : ℂ) ^ 2) * embed c) = embed c := by field_simp
    rw [hh]
  have hs : (t : ℝ) ^ 2 • star (embed q • ofGroup g) = star (embed c • ofGroup g) := by
    rw [← star_trivial ((t : ℝ) ^ 2), ← star_smul, hh]
  change gram ((t : ℝ) • (1 + embed q • ofGroup g)) = _
  rw [gram_smul_real, group_square, embed_norm_sq, smul_add, smul_smul, smul_add, hh, hs]
  push_cast
  rfl

/-- An exactly rational correction with coefficients no larger than t²
fits inside any rational slack δ covering 2·|S|·t². -/
theorem absorb (x : Alg G) (hx : star x = x) (hR : Rational x)
    (S : Finset G) (hS : x.coeff.support ⊆ S)
    (δ t : ℚ) (ht : 0 < t) (hBudget : 2 * (S.card : ℚ) * t ^ 2 ≤ δ)
    (hSmall : ∀ g ∈ S, ‖x.coeff g‖ ≤ (t : ℝ) ^ 2) :
    RationalSOS ((δ : ℝ) • (1 : Alg G) + x) := by
  classical
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice ((rational_iff_coeff x).mp hR)
  let a (g : G) : Gaussian := (algebraMap ℚ Gaussian (1 / 2)) * c g
  have ha (g : G) : embed (a g) = (1 / 2 : ℂ) * x.coeff g := by simp [a, hc]
  let q (g : G) : Gaussian := (algebraMap ℚ Gaussian (1 / t ^ 2)) * a g
  let z (g : G) : Alg G := (t : ℝ) • (1 + embed (q g) • ofGroup g)
  have hZ (g : G) : Rational (z g) :=
    (rational_one.add (rational_smul_ofGroup _ _)).smul_rat t
  let R : ℚ := ∑ g ∈ S, t ^ 2 * (1 + (q g).norm)
  have hRoot : RationalSOS (∑ g ∈ S, gram (z g)) := sum_squares S z fun g _ => hZ g
  have hCoeff : (∑ g ∈ S, embed (a g) • ofGroup g) = (1 / 2 : ℝ) • x := by
    simp_rw [ha, ← smul_smul]
    rw [← Finset.smul_sum, sum_of_coeff x S hS, ← algebraMap_smul ℂ (1 / 2 : ℝ) x]
    norm_num
  have hStar : (∑ g ∈ S, star (embed (a g) • ofGroup g)) = (1 / 2 : ℝ) • x := by
    let e : Alg G ≃+ Alg G := starAddEquiv
    change (∑ g ∈ S, e (embed (a g) • ofGroup g)) = _
    rw [← map_sum, hCoeff]
    change star ((1 / 2 : ℝ) • x) = _
    rw [star_smul, star_trivial, hx]
  have he : (∑ g ∈ S, gram (z g)) = (R : ℝ) • (1 : Alg G) + x := by
    have hz (g : G) : gram (z g) =
        ((t ^ 2 * (1 + (q g).norm) : ℚ) : ℝ) • (1 : Alg G) +
          (embed (a g) • ofGroup g + star (embed (a g) • ofGroup g)) :=
      absorption_root t ht.ne' (a g) g
    simp_rw [hz]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_add_distrib, hCoeff, hStar,
      ← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]
    simp [R]
  have hqBound (g : G) (hg : g ∈ S) : ‖embed (q g)‖ ≤ 1 := by
    have hq : embed (q g) = (1 / ((t : ℂ) ^ 2)) * ((1 / 2 : ℂ) * x.coeff g) := by
      simp [q, ha]
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    rw [hq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ratCast, abs_of_pos htR,
      norm_mul, norm_div, norm_one, Complex.norm_two]
    have hp := hSmall g hg
    have hq : 0 < (t : ℝ) ^ 2 := by positivity
    calc
      _ ≤ (1 / ((t : ℝ) ^ 2)) * (1 / 2 * (t : ℝ) ^ 2) := by gcongr
      _ ≤ 1 := by field_simp; norm_num
  have hLe (g : G) (hg : g ∈ S) : t ^ 2 * (1 + (q g).norm) ≤ 2 * t ^ 2 := by
    have h := hqBound g hg
    have hq' : ((q g).norm : ℝ) ≤ 1 := by
      rw [← embed_norm_sq]
      nlinarith [norm_nonneg (embed (q g))]
    have hqR : (q g).norm ≤ 1 := by exact_mod_cast hq'
    calc
      _ ≤ t ^ 2 * (1 + 1) := by gcongr
      _ = _ := by ring
  have hR' : R ≤ δ := by
    calc
      R ≤ ∑ _g ∈ S, 2 * t ^ 2 := Finset.sum_le_sum hLe
      _ = 2 * (S.card : ℚ) * t ^ 2 := by simp; ring
      _ ≤ δ := hBudget
  rw [he] at hRoot
  have hsc := rational_scalar (G := G) (δ - R) (sub_nonneg.mpr hR')
  have h := hsc.add hRoot
  rw [← add_assoc, ← add_smul] at h
  push_cast at h
  rwa [sub_add_cancel] at h

end Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSResidual
