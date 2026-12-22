module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovConcreteCylinders
import Mathlib.Tactic

/-! Unit row and column shears preserve the cutoff exactly.
They add the unchanged character to the other coordinate and
are used for the valuation-cell transitions A→B and C→B. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovUnitCylinderShears

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovCylinderShears
open EJKassabovConcreteCylinders EJKassabovRectangularAction EJKassabovMonomials
open CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem act_transport (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (s t : EL I J X) (hs : s⁻¹ = s) (v : H) :
    U t (U s v) = U s (U (s * t * s⁻¹) v) := by
  have he : t * s = s * (s * t * s⁻¹) := by
    calc
      _ = s * (s⁻¹ * t * s) := by group
      _ = s * (s * t * s) := by rw [hs]
      _ = _ := by rw [hs]
  rw [← act_mul, ← act_mul, he]

theorem row_character_unit_shear (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (i j : I) (hij : i ≠ j) (n : ℕ) (r : Character I J X n) (v : H)
    (hv : HasCharacter U n r v) :
    HasCharacter U n (fun k l w => if k = j then r k l w ^^ r i l w else r k l w)
      (U (root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij) 1) v) := by
  let s : EL I J X := root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij) 1
  intro k l w
  have ht := act_transport U s (translation k l w.val)
    (root_inverse_eq_self _ _ _ _) v
  change U (translation k l w.val) (U s v) = _
  rw [ht]
  by_cases hk : k = j
  · subst k
    have he := row_shear_single_at i j hij l (1 : RingA X) (monomial w.val)
    rw [one_mul] at he
    change s * translation j l w.val * s⁻¹ = translation j l w.val * translation i l w.val at he
    rw [he, act_mul, hv i l w, map_smul, hv j l w, map_smul, map_smul, smul_smul]
    simp only [ite_true, sign_xor, s]
    rw [mul_comm]
  · have he := row_shear_single_away i j k hij (Ne.symm hk) l (1 : RingA X) (monomial w.val)
    change s * translation k l w.val * s⁻¹ = translation k l w.val at he
    rw [he, hv k l w, map_smul]
    simp only [ite_eq_right hk, s]

theorem column_character_unit_shear (U : EL I J X →* H ≃ₗᵢ[ℝ] H)
    (i j : J) (hij : i ≠ j) (n : ℕ) (r : Character I J X n) (v : H)
    (hv : HasCharacter U n r v) :
    HasCharacter U n (fun k l w => if l = i then r k l w ^^ r k j w else r k l w)
      (U (root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij) 1) v) := by
  let s : EL I J X := root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij) 1
  intro k l w
  have ht := act_transport U s (translation k l w.val)
    (root_inverse_eq_self _ _ _ _) v
  change U (translation k l w.val) (U s v) = _
  rw [ht]
  by_cases hl : l = i
  · subst l
    have he := column_shear_single_at i j hij k (1 : RingA X) (monomial w.val)
    rw [mul_one] at he
    change s * translation k i w.val * s⁻¹ = translation k i w.val * translation k j w.val at he
    rw [he, act_mul, hv k j w, map_smul, hv k i w, map_smul, map_smul, smul_smul]
    simp only [ite_true, sign_xor, s]
    rw [mul_comm]
  · have he := column_shear_single_away i j l hij hl k (1 : RingA X) (monomial w.val)
    change s * translation k l w.val * s⁻¹ = translation k l w.val at he
    rw [he, hv k l w, map_smul]
    simp only [ite_eq_right hl, s]

variable [Fintype X]

theorem concrete_mem_event_of_partial_labels (U : EL I J X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (s : Finset (Fin (Fintype.card (Positions I J X N)) → Bool)) (v : H)
    (h : ∀ r ∉ s,
      ∃ (i : I) (j : J) (w : WordsBelow X N) (b : Bool),
        decodeLabel N r i j w ≠ b ∧ U (translation i j w.val) v = sign b • v) :
    v ∈ event (observables U N) s := by
  apply mem_event_of_incompatible_labels _ (involutive_observables U N) (commute_observables U N)
  intro r hr
  obtain ⟨i, j, w, b, hn, he⟩ := h r hr
  let K := (indexEquiv N).symm (i, j, w)
  refine ⟨K, b, hn, ?_⟩
  have hK : indexEquiv N K = (i, j, w) := (indexEquiv N).apply_symm_apply _
  change U (translation (indexEquiv N K).1 (indexEquiv N K).2.1 (indexEquiv N K).2.2.val) v = _
  rwa [hK]

end Papers.LowTotalDegree.BCSHalting.EJKassabovUnitCylinderShears
