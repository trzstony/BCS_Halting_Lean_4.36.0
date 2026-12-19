module

public import Papers.LowTotalDegree.MeasurableJoint
public import Papers.LowTotalDegree.MeasurableScoreFinite
import Mathlib.Tactic

/-! Regrouping finite measurement outcomes with identical measurable sign strings. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset MeasureTheory
open scoped ComplexOrder

variable {d α J : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace α] [Fintype J]

local notation "M" => Matrix d d ℂ

private lemma sum_finite_fibers {A B : Type*} [AddCommMonoid A] [DecidableEq B]
    (s : J → B) (f : J → A) :
    (∑ b : univ.image s, ∑ j ∈ univ.filter (fun j => s j = b.val), f j) = ∑ j, f j := by
  rw [sum_coe_sort (univ.image s) (fun b => ∑ j ∈ univ.filter (fun j => s j = b), f j)]
  exact sum_fiberwise_of_maps_to (g := s) (fun j _ => mem_image_of_mem s (mem_univ j)) f

/-- Upon merging outcomes with the same measurable sign, the integrated correlation and
the POVM normalization are unchanged, and the number of distinct labels cannot increase. -/
theorem effectPOVM_group_signs (F : J → M) (hF : EffectPOVM F)
    (s₀ : J → α → Bool) (hSign : ∀ j, Measurable (s₀ j)) (B : α → M) (μ : Measure α)
    (hI : ∀ j, Integrable (fun i => sgn (s₀ j i) * Setup.tauR (F j * B i)) μ) :
    ∃ (t : Finset (α → Bool)) (G : t → M), t.card ≤ Fintype.card J ∧
      (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
      (∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * B i) ∂μ) =
        ∑ j, ∫ i, sgn (s₀ j i) * Setup.tauR (F j * B i) ∂μ := by
  classical
  let t := univ.image s₀
  let fiber (s : α → Bool) : Finset J := univ.filter (fun j => s₀ j = s)
  let G (s : t) : M := ∑ j ∈ fiber s.val, F j
  have hmeas (s : t) : Measurable s.val := by
    obtain ⟨j, _, hj⟩ := mem_image.mp s.property
    exact hj ▸ hSign j
  have hG : EffectPOVM G := ⟨fun s => posSemidef_sum _ fun j _ => hF.1 j, by
    exact (sum_finite_fibers s₀ F).trans hF.2⟩
  have hscore (s : t) (i : α) :
      sgn (s.val i) * Setup.tauR (G s * B i) =
        ∑ j ∈ fiber s.val, sgn (s₀ j i) * Setup.tauR (F j * B i) := by
    simp only [G, Setup.tauR, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_div,
      Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hs := (mem_filter.mp hj).2
    rw [hs]
  refine ⟨t, G, card_image_le.trans_eq card_univ, hmeas, hG, ?_⟩
  calc
    _ = ∑ s : t, ∑ j ∈ fiber s.val, ∫ i, sgn (s₀ j i) * Setup.tauR (F j * B i) ∂μ := by
      refine sum_congr rfl fun s _ => ?_
      simp_rw [hscore s]
      exact integral_finsetSum _ fun j _ => hI j
    _ = _ := sum_finite_fibers s₀ _

end Papers.LowTotalDegree.Joint
