module

public import Papers.LowTotalDegree.RevisedTensor.BlockContraction
import Mathlib.Tactic

/-! The conditional collision law is preserved by Cartesian products. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Finset

variable {S Q A G S' Q' A' G' : Type*}
  [Fintype S] [Fintype Q] [Fintype S'] [Fintype Q']

noncomputable def CommonBlockLaw.prod (l : CommonBlockLaw S Q) (r : CommonBlockLaw S' Q') :
    CommonBlockLaw (S × S') (Q × Q') where
  point x := l.point x.1 * r.point x.2
  point_nonneg x := mul_nonneg (l.point_nonneg _) (r.point_nonneg _)
  point_total := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, l.point_total, r.point_total, one_mul]
  joint s z x := l.joint s.1 z.1 x.1 * r.joint s.2 z.2 x.2
  joint_nonneg s z x := mul_nonneg (l.joint_nonneg ..) (r.joint_nonneg ..)
  marginal s x := l.marginal s.1 x.1 * r.marginal s.2 x.2
  marginal_nonneg s x := mul_nonneg (l.marginal_nonneg ..) (r.marginal_nonneg ..)
  marginal_point x := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, l.marginal_point, r.marginal_point]
  marginal_last s z := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, l.marginal_last, r.marginal_last]
  marginal_middle s x := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, l.marginal_middle, r.marginal_middle]
  independent z x := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, l.independent, r.independent]
    ring

def productEval (f : S → Q → G → A) (g : S' → Q' → G' → A')
    (s : S × S') (x : Q × Q') (u : G × G') : A × A' :=
  (f s.1 x.1 u.1, g s.2 x.2 u.2)

open scoped Classical in
def CommonBlockLaw.HasCollision (l : CommonBlockLaw S Q) (f : S → Q → G → A) : Prop :=
  ∀ s z g k, f s z g ≠ f s z k →
    (∑ x, if f s x g = f s x k then l.joint s z x else 0) ≤
      (∑ x, l.joint s z x) / 2

theorem CommonBlockLaw.HasCollision.prod {l : CommonBlockLaw S Q}
    {r : CommonBlockLaw S' Q'} {f : S → Q → G → A} {g : S' → Q' → G' → A'}
    (hl : l.HasCollision f) (hr : r.HasCollision g) :
    (l.prod r).HasCollision (productEval f g) := by
  classical
  intro s z a b hab
  let P (x : Q) := l.joint s.1 z.1 x
  let R (x : Q') := r.joint s.2 z.2 x
  let U (x : Q) := if f s.1 x a.1 = f s.1 x b.1 then P x else 0
  let V (x : Q') := if g s.2 x a.2 = g s.2 x b.2 then R x else 0
  have hmask (x : Q × Q') :
      (@ite ℝ (productEval f g s x a = productEval f g s x b)
        (Classical.propDecidable _) ((l.prod r).joint s z x) 0) =
        U x.1 * V x.2 := by
    by_cases h : f s.1 x.1 a.1 = f s.1 x.1 b.1 <;>
      by_cases h' : g s.2 x.2 a.2 = g s.2 x.2 b.2 <;>
      simp [productEval, U, V, P, R, CommonBlockLaw.prod, h, h']
  have hU : (∑ x, U x) ≤ ∑ x, P x := by
    refine sum_le_sum fun x _ => ?_
    unfold U
    split_ifs
    · exact le_rfl
    · exact l.joint_nonneg ..
  have hV : (∑ x, V x) ≤ ∑ x, R x := by
    refine sum_le_sum fun x _ => ?_
    unfold V
    split_ifs
    · exact le_rfl
    · exact r.joint_nonneg ..
  have hU0 : 0 ≤ ∑ x, U x := sum_nonneg fun x _ => ite_nonneg (l.joint_nonneg ..) le_rfl
  have hV0 : 0 ≤ ∑ x, V x := sum_nonneg fun x _ => ite_nonneg (r.joint_nonneg ..) le_rfl
  -- Separate the two masked factors; a differing coordinate supplies the half.
  have hs : (∑ x : Q × Q', U x.1 * V x.2) = (∑ x, U x) * ∑ x, V x := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hq : (∑ x : Q × Q', P x.1 * R x.2) = (∑ x, P x) * ∑ x, R x := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [sum_congr rfl (fun x _ => hmask x), hs]
  change _ ≤ (∑ x : Q × Q', P x.1 * R x.2) / 2
  rw [hq]
  by_cases hd : f s.1 z.1 a.1 = f s.1 z.1 b.1
  · have hd' : g s.2 z.2 a.2 ≠ g s.2 z.2 b.2 := by
      intro he
      exact hab (Prod.ext hd he)
    have hh := mul_le_mul hU (hr _ _ _ _ hd') hV0 (hU0.trans hU)
    exact hh.trans_eq (by ring)
  · have hh := mul_le_mul (hl _ _ _ _ hd) hV hV0
      ((hU0.trans (hl _ _ _ _ hd)))
    exact hh.trans_eq (by ring)

end Papers.LowTotalDegree.RevisedTensor
