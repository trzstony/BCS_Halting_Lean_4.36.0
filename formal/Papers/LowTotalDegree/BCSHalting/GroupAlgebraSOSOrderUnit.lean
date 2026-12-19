module

public import Papers.LowTotalDegree.BCSHalting.ComplexGroupAlgebraStar
public import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic

/-! Archimedean order unit for the actual Hermitian SOS cone of the
complex group algebra. The proof never uses infinite sums or a topology
on the group. All square roots in the support bound use only the support
of the original element and the identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSOrderUnit

open ComplexGroupAlgebraStar MonoidAlgebra
open scoped ComplexGroupAlgebraStar BigOperators

variable {G : Type} [Group G]

def gram (x : Alg G) : Alg G := star x * x

/-- Finite Hermitian sums of squares, allowing a prescribed support for
every square root, rather than imposing a support bound on the sum. -/
def SupportedSOS (s : Set G) (x : Alg G) : Prop :=
  ∃ l : List (Alg G), (l.map gram).sum = x ∧
    ∀ q ∈ l, (↑q.coeff.support : Set G) ⊆ s

abbrev IsSOS (x : Alg G) : Prop := SupportedSOS Set.univ x

theorem SupportedSOS.mono {s t : Set G} {x : Alg G} (h : SupportedSOS s x) (hst : s ⊆ t) :
    SupportedSOS t x := by
  obtain ⟨l, h, hl⟩ := h
  exact ⟨l, h, fun q hq => (hl q hq).trans hst⟩

theorem zero (s : Set G) : SupportedSOS s (0 : Alg G) := ⟨[], rfl, by simp⟩

theorem square {s : Set G} (q : Alg G) (hq : (↑q.coeff.support : Set G) ⊆ s) :
    SupportedSOS s (gram q) := ⟨[q], by simp, by simpa using hq⟩

theorem SupportedSOS.add {s : Set G} {x y : Alg G} (hx : SupportedSOS s x)
    (hy : SupportedSOS s y) : SupportedSOS s (x + y) := by
  obtain ⟨l, hl, hL⟩ := hx
  obtain ⟨m, hm, hM⟩ := hy
  exact ⟨l ++ m, by simp [hl, hm], fun q hq =>
    (List.mem_append.mp hq).elim (hL q) (hM q)⟩

theorem SupportedSOS.smul {s : Set G} {x : Alg G} (hx : SupportedSOS s x)
    (c : ℝ) (hc : 0 ≤ c) : SupportedSOS s (c • x) := by
  obtain ⟨l, h, hl⟩ := hx
  have hsq (q : Alg G) : gram (Real.sqrt c • q) = c • gram q := by
    rw [gram, star_smul, star_trivial, smul_mul_smul_comm, Real.mul_self_sqrt hc, gram]
  have hscale (l' : List (Alg G)) :
      ((l'.map (Real.sqrt c • ·)).map gram).sum = c • (l'.map gram).sum := by
    induction l' with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, hsq, smul_add, ih]
  refine ⟨l.map (Real.sqrt c • ·), (hscale l).trans (congrArg (c • ·) h), ?_⟩
  intro q hq g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  apply hl p hp
  change g ∈ (Real.sqrt c • p.coeff).support at hg
  exact Finsupp.support_smul hg

theorem sum_supported {J : Type} (S : Finset J) {s : Set G} (f : J → Alg G)
    (h : ∀ j ∈ S, SupportedSOS s (f j)) : SupportedSOS s (∑ j ∈ S, f j) := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => zero s
  | @insert j S hj ih =>
    intro h
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem one {s : Set G} (hs : (1 : G) ∈ s) : SupportedSOS s (1 : Alg G) := by
  have h : (↑(1 : Alg G).coeff.support : Set G) ⊆ s := by
    intro g hg
    by_cases he : g = 1
    · simpa [he] using hs
    · classical
      exfalso
      apply Finsupp.mem_support_iff.mp hg
      simp [MonoidAlgebra.one_def, coeff_single, Ne.symm he]
  simpa [gram] using square (1 : Alg G) h

theorem coeff_single_supported (g : G) (c : ℂ) (k : G)
    (hk : k ∈ (c • ofGroup g : Alg G).coeff.support) : k = g := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp hk
  change (c • MonoidAlgebra.of ℂ G g : Alg G).coeff k = 0
  rw [smul_of, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm h)]

theorem group_square (g : G) (c : ℂ) :
    gram (1 + c • ofGroup g) =
      (1 + ‖c‖ ^ 2 : ℝ) • (1 : Alg G) + (c • ofGroup g + star (c • ofGroup g)) := by
  have hn : star (c • ofGroup g) * (c • ofGroup g) = (‖c‖ ^ 2 : ℝ) • (1 : Alg G) := by
    rw [star_smul, smul_mul_smul_comm, star_ofGroup_mul, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow]
    rfl
  simp only [gram, star_add, star_one, add_mul, mul_add, one_mul, mul_one, hn, add_smul, one_smul]
  abel

/-- The manuscript's normalized group-element square identity. -/
theorem unit_group_square (g : G) (c : ℂ) (hc : ‖c‖ = 1) :
    gram (1 + c • ofGroup g) = (2 : Alg G) + (c • ofGroup g + star (c • ofGroup g)) := by
  rw [group_square, hc]
  norm_num [two_smul]

theorem group_square_supported {s : Set G} (g : G) (c : ℂ) (h1 : (1 : G) ∈ s) (hg : g ∈ s) :
    SupportedSOS s ((1 + ‖c‖ ^ 2 : ℝ) • (1 : Alg G) + (c • ofGroup g + star (c • ofGroup g))) := by
  rw [← group_square]
  apply square
  intro k hk
  by_cases h1k : k = 1
  · exact h1k.symm ▸ h1
  by_cases hgk : k = g
  · exact hgk.symm ▸ hg
  · classical
    exfalso
    apply Finsupp.mem_support_iff.mp hk
    rw [coeff_add, Finsupp.add_apply]
    change (1 : Alg G).coeff k + (c • MonoidAlgebra.of ℂ G g : Alg G).coeff k = 0
    rw [smul_of]
    simp [MonoidAlgebra.one_def, coeff_single, Ne.symm h1k, Ne.symm hgk]

def budget (x : Alg G) : ℝ := ∑ g ∈ x.coeff.support, (1 + ‖x.coeff g‖ ^ 2)

omit [Group G] in
theorem budget_nonneg (x : Alg G) : 0 ≤ budget x :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem sum_basis (x : Alg G) : (∑ g ∈ x.coeff.support, x.coeff g • ofGroup g) = x := by
  simp only [ofGroup, smul_of]
  exact MonoidAlgebra.sum_coeff_single x

private theorem sum_star_basis (x : Alg G) :
    (∑ g ∈ x.coeff.support, star (x.coeff g • ofGroup g)) = star x := by
  let e : Alg G ≃+ Alg G := starAddEquiv
  change (∑ g ∈ x.coeff.support, e (x.coeff g • ofGroup g)) = e x
  rw [← map_sum, sum_basis]

theorem supported_double (x : Alg G) :
    SupportedSOS ({1} ∪ ↑x.coeff.support) (budget x • (1 : Alg G) + (x + star x)) := by
  let f (g : G) := (1 + ‖x.coeff g‖ ^ 2 : ℝ) • (1 : Alg G) +
    (x.coeff g • ofGroup g + star (x.coeff g • ofGroup g))
  have h := sum_supported (s := ({1} : Set G) ∪ ↑x.coeff.support) x.coeff.support f
    (fun g hg => group_square_supported g (x.coeff g) (Or.inl rfl) (Or.inr hg))
  have hl : (∑ g ∈ x.coeff.support, (1 + ‖x.coeff g‖ ^ 2 : ℝ) • (1 : Alg G)) =
      budget x • (1 : Alg G) := by
    unfold budget
    rw [Finset.sum_smul]
  have hr : (∑ g ∈ x.coeff.support, (x.coeff g • ofGroup g + star (x.coeff g • ofGroup g))) =
      x + star x := by
    rw [Finset.sum_add_distrib, sum_basis, sum_star_basis]
  have he : (∑ g ∈ x.coeff.support, f g) = budget x • (1 : Alg G) + (x + star x) := by
    unfold f
    rw [Finset.sum_add_distrib, hl, hr]
  rwa [he] at h

def orderUnitBound (x : Alg G) : ℝ := 1 + budget x / 2

omit [Group G] in
theorem orderUnitBound_pos (x : Alg G) : 0 < orderUnitBound x := by
  unfold orderUnitBound
  linarith [budget_nonneg x]

theorem supported_orderUnit_plus (x : Alg G) (hx : star x = x) :
    SupportedSOS ({1} ∪ ↑x.coeff.support) (orderUnitBound x • (1 : Alg G) + x) := by
  have h := (supported_double x).smul (1 / 2 : ℝ) (by norm_num)
  have h1 : SupportedSOS ({1} ∪ ↑x.coeff.support) (1 : Alg G) := one (Or.inl rfl)
  have ht := h1.add h
  rw [hx, ← two_smul ℝ x, smul_add, smul_smul, smul_smul] at ht
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at ht
  have he : orderUnitBound x • (1 : Alg G) + x =
      1 + (((1 / 2 : ℝ) * budget x) • (1 : Alg G) + x) := by
    rw [orderUnitBound, add_smul, one_smul, add_assoc]
    rw [show budget x / 2 = (1 / 2 : ℝ) * budget x by ring]
  rwa [he]

omit [Group G] in
theorem budget_neg (x : Alg G) : budget (-x) = budget x := by
  have hs : (-x).coeff.support = x.coeff.support := by rw [coeff_neg, Finsupp.support_neg]
  unfold budget
  rw [hs]
  simp

theorem supported_orderUnit_minus (x : Alg G) (hx : star x = x) :
    SupportedSOS ({1} ∪ ↑x.coeff.support) (orderUnitBound x • (1 : Alg G) - x) := by
  have hs : (-x).coeff.support = x.coeff.support := by rw [coeff_neg, Finsupp.support_neg]
  have hm := supported_orderUnit_plus (-x) (by rw [star_neg, hx])
  simpa only [hs, orderUnitBound, budget_neg, sub_eq_add_neg] using hm

abbrev Hermitian (G : Type) [Group G] := selfAdjoint.submodule ℝ (Alg G)

def identity : Hermitian G := ⟨1, star_one _⟩

def cone : PointedCone ℝ (Hermitian G) where
  carrier := {x | IsSOS x.val}
  zero_mem' := zero _
  add_mem' := fun h k => SupportedSOS.add h k
  smul_mem' := fun ⟨c, hc⟩ _ h => SupportedSOS.smul h c hc

theorem orderUnit (x : Hermitian G) :
    ∃ c : ℝ, 0 < c ∧ c • identity + x ∈ cone ∧ c • identity - x ∈ cone :=
  ⟨orderUnitBound x.val, orderUnitBound_pos x.val,
    (supported_orderUnit_plus x.val x.prop).mono (Set.subset_univ _),
    (supported_orderUnit_minus x.val x.prop).mono (Set.subset_univ _)⟩

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSOrderUnit
