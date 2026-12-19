module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A deterministic coordinate selection lemma for the ALT orthogonalization.
The penalized potential is maximized on the cube. Its first derivatives put
the maximum in the interior, while its second derivatives bound the sum
of the leakage over the partition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchScalar

open Set Filter SignType
open scoped Topology

theorem no_positive_second_at_max {f g : ℝ → ℝ} {a b x q : ℝ}
    (hx : x ∈ Ioo a b) (hMax : IsMaxOn f (Icc a b) x)
    (hDeriv : ∀ y, HasDerivAt f (g y) y) (hSecond : HasDerivAt g q x) :
    q ≤ 0 := by
  by_contra! hn
  have hFun : deriv f = g := funext fun y => (hDeriv y).deriv
  have hMax' : IsLocalMax f x :=
    (hMax.isLocalMaxOn).isLocalMax (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
  have hz : g x = 0 := hMax'.hasDerivAt_eq_zero (hDeriv x)
  rw [← hFun] at hSecond hz
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (hSecond.deriv.symm ▸ hn) hz
  have hpos : ∀ᶠ y in 𝓝[>] x, 0 < deriv f y := by
    have hsign' : ∀ᶠ y in 𝓝[>] x, sign (deriv f y) = sign (y - x) :=
      hsign.filter_mono nhdsWithin_le_nhds
    filter_upwards [hsign', self_mem_nhdsWithin] with y hy hy'
    have hy'' : x < y := hy'
    exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hy'')))
  obtain ⟨c, hc, hc'⟩ := (nhdsGT_basis x).eventually_iff.mp hpos
  let z := min c b
  have hz' : x < z := lt_min hc hx.2
  have hStrict : StrictMonoOn f (Icc x z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y _ => (hDeriv y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    exact hc' ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have h1 := hStrict (left_mem_Icc.mpr hz'.le) (right_mem_Icc.mpr hz'.le) hz'
  exact (not_lt_of_ge (hMax ⟨hx.1.le.trans hz'.le, min_le_right _ _⟩)) h1

theorem interior_of_endpoint_derivatives {f g : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hMax : IsMaxOn f (Icc a b) x)
    (hDeriv : ∀ y, HasDerivAt f (g y) y) (ha : 0 < g a) (hb : g b < 0)
    (hg : Continuous g) : x ∈ Ioo a b := by
  refine ⟨?_, ?_⟩
  · by_contra! hh
    have hEq : x = a := le_antisymm hh hx.1
    subst x
    have ha' := (hg.continuousAt.eventually (eventually_gt_nhds ha)).filter_mono
      (show 𝓝[>] a ≤ 𝓝 a from nhdsWithin_le_nhds)
    obtain ⟨c, hc, hc'⟩ := (nhdsGT_basis a).eventually_iff.mp ha'
    let z := min c b
    have hz : a < z := lt_min hc hab
    have hStrict : StrictMonoOn f (Icc a z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y _ => (hDeriv y).continuousAt.continuousWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      rw [(hDeriv y).deriv]
      exact hc' ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    exact (not_lt_of_ge (hMax ⟨hz.le, min_le_right _ _⟩))
      (hStrict (left_mem_Icc.mpr hz.le) (right_mem_Icc.mpr hz.le) hz)
  · by_contra! hh
    have hEq : x = b := le_antisymm hx.2 hh
    subst x
    have hb' := (hg.continuousAt.eventually (eventually_lt_nhds hb)).filter_mono
      (show 𝓝[<] b ≤ 𝓝 b from nhdsWithin_le_nhds)
    obtain ⟨c, hc, hc'⟩ := (nhdsLT_basis b).eventually_iff.mp hb'
    let z := max c a
    have hz : z < b := max_lt hc hab
    have hStrict : StrictAntiOn f (Icc z b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y _ => (hDeriv y).continuousAt.continuousWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      rw [(hDeriv y).deriv]
      exact hc' ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
    exact (not_lt_of_ge (hMax ⟨le_max_right _ _, hz.le⟩))
      (hStrict (left_mem_Icc.mpr hz.le) (right_mem_Icc.mpr hz.le) hz)

end Papers.LowTotalDegree.BCSHalting.ALTStretchScalar
