module

public import Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdanRestriction
import Mathlib.Tactic

/-! For a discrete property (T) group, the usual existential Kazhdan
pair suffices for any chosen finite generating family. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan

open AbstractSOSCompiler
open HaltingGroupWitness (Word value)
open PrimitiveGaussianCodes (RatCode ratValue)
open MatrixSOSEffectiveCertificate SlofstraSixRows
open scoped InnerProductSpace BigOperators Matrix MatrixOrder ComplexOrder

variable {I G : Type} [Group G]

/-- Property (T) for a discrete group: some finite set of elements and
positive constant form a Kazhdan pair. The test set need not generate. -/
def DiscretePropertyT (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (test : Fin n → G) (κ : ℝ), 0 < κ ∧ KazhdanGap test κ

private theorem word_displacement_le {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (gen : I → G) (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H) (d : ℝ)
    (h : ∀ i, ‖π (gen i) ξ - ξ‖ ≤ d) (w : Word I) :
    ‖π (value gen w) ξ - ξ‖ ≤ (w.length : ℝ) * d := by
  have comp (g j : G) : π (g * j) ξ = π g (π j ξ) := by rw [map_mul]; rfl
  have inv (g : G) : ‖π g⁻¹ ξ - ξ‖ = ‖π g ξ - ξ‖ := by
    have he : π g (π g⁻¹ ξ) = ξ := by rw [← comp, mul_inv_cancel]; simp
    calc
      ‖π g⁻¹ ξ - ξ‖ = ‖π g (π g⁻¹ ξ - ξ)‖ := ((π g).norm_map _).symm
      _ = ‖ξ - π g ξ‖ := by rw [(π g).map_sub, he]
      _ = ‖π g ξ - ξ‖ := norm_sub_rev _ _
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    let g := if b then (gen i)⁻¹ else gen i
    have hg : ‖π g ξ - ξ‖ ≤ d := by
      cases b
      · exact h i
      · change ‖π (gen i)⁻¹ ξ - ξ‖ ≤ d
        rw [inv]
        exact h i
    rw [HaltingGroupWitness.value_cons]
    change ‖π (g * value gen w) ξ - ξ‖ ≤ (↑(((i, b) :: w).length) : ℝ) * d
    rw [comp]
    calc
      ‖π g (π (value gen w) ξ) - ξ‖ =
          ‖(π g (π (value gen w) ξ) - π g ξ) + (π g ξ - ξ)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖π g (π (value gen w) ξ) - π g ξ‖ + ‖π g ξ - ξ‖ := norm_add_le _ _
      _ = ‖π (value gen w) ξ - ξ‖ + ‖π g ξ - ξ‖ := by
        rw [← (π g).map_sub, (π g).norm_map]
      _ ≤ (w.length : ℝ) * d + d := add_le_add ih hg
      _ = (↑(((i, b) :: w).length) : ℝ) * d := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- A witness for property (T) gives a positive Kazhdan gap for any
fixed finite generating family, whether or not it is symmetric. -/
theorem kazhdanGap_of_propertyT (gen : I → G)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (hT : DiscretePropertyT G) :
    ∃ k : ℝ, 0 < k ∧ KazhdanGap gen k := by
  obtain ⟨n, test, κ, hκ, htest⟩ := hT
  have hword (i : Fin n) : ∃ w : Word I, value gen w = test i :=
    value_surjective gen hgen (test i)
  choose word hword using hword
  let L := ∑ i, (word i).length
  let k := κ / ((L : ℝ) + 1)
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hk : 0 < k := div_pos hκ hL
  refine ⟨k, hk, ?_⟩
  intro H _ _ _ π hπ ξ hξ
  let d := k * ‖ξ‖
  have hd : 0 < d := mul_pos hk (norm_pos_iff.mpr hξ)
  by_contra! hgenGap
  obtain ⟨i, hi⟩ := htest H π hπ ξ hξ
  have hi' := word_displacement_le gen π ξ d (fun j => (hgenGap j).le) (word i)
  rw [hword] at hi'
  have hlen : ((word i).length : ℝ) ≤ L := by
    exact_mod_cast (Finset.single_le_sum (fun j _ => Nat.zero_le (word j).length)
      (Finset.mem_univ i))
  have heq : ((L : ℝ) + 1) * d = κ * ‖ξ‖ := by
    unfold d k
    field_simp
  have hlt : (L : ℝ) * d < κ * ‖ξ‖ := by
    rw [← heq, add_mul, one_mul]
    exact lt_add_of_pos_right _ hd
  exact (hi.trans (hi'.trans (mul_le_mul_of_nonneg_right hlen hd.le))).not_gt hlt

open scoped Matrix.Norms.Frobenius in
/-- Effective commutator lemma assuming just discrete property (T), a finite
generating family, and its total computable word problem. -/
theorem effectiveCommutator_of_propertyT {k : ℕ} (gen : Fin k → G)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (hT : DiscretePropertyT G)
    (decideIdentity : Word (Fin k) → Bool) (hdecComp : Computable decideIdentity)
    (hdec : ∀ w, decideIdentity w = true ↔ value gen w = 1) :
    ∃ C : ℕ, ∃ out : Word (Fin k) × PositiveCode → List (Word (Fin k)) × RatCode,
      Computable out ∧ ∀ a,
        (∀ r ∈ (out a).1, value gen r = 1) ∧ 0 < ratValue (out a).2 ∧
        ∀ (m : Type) [Fintype m] [DecidableEq m]
          (U : Fin k → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ),
          (1 - Xᴴ * X).PosSemidef →
          (∀ r ∈ (out a).1, hsDistance (value U r) 1 ≤ (ratValue (out a).2 : ℝ)) →
          commutatorNorm (value U a.1) X ^ 2 ≤
            (C : ℝ) * (∑ i, commutatorNorm (U i) X ^ 2) + (ratValue a.2.val : ℝ) := by
  obtain ⟨κ, hκ, hgap⟩ := kazhdanGap_of_propertyT gen hgen hT
  exact effectiveCommutator_of_kazhdan gen hgen κ hκ hgap
    decideIdentity hdecComp hdec

end Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan
