import NativeRevisionOperatorRowRelator
import NativeRevisionOperatorCertificate
import NativeRevisionOperatorCeiling
import HaltingLCSLocalRestriction
import HaltingLCSLocalUniform

/-! Exact reflection defect as in (eq:defect) of the December 28 manuscript.
No strategy rounding is required for a reflection assignment supplied directly.
The old local certificate compiler is reused with arbitrary input presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows BaseRestrictionGap BaseWeightedRelators
open HaltingLCSWeightedRounding HaltingConjugacyWords
open HaltingLCS.LocalWeighted HaltingLCSWeightedMarker
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {d V : Type} [Fintype d] [DecidableEq d]

variable {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
variable (rels : R → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I)
variable (ν : R → ℚ) (hν : ∀ r, 0 < ν r)
variable [Nonempty d]
include hν

/-- Direct certificate lower bound, for every common finite matrix dimension
and every reflection tuple, using the exact four row terms. -/
theorem weighted_operator_gap (δ : ℝ) (hδ : 0 < δ)
    (S : LocalSlots rels W) (Z : GlobalVar rels W → U d)
    (hZ : ∀ v, Z v * Z v = 1)
    (hRel : ∀ r, (rels r).length ≤ 5) (hW : W.length ≤ 5)
    (hMean : 1 / 2 ≤ hsDistance (HaltingGroupWitness.value (originalU rels W Z) W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) * hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2) :
    min (δ / 2) (1 / 16) / (4 * (uniformBound 5 : ℝ)^3) <
      ∑ r, (rowWeightRat rels W ν r : ℝ) *
        rowDefect Z (globalSlot rels W S r) ((layout rels W).rhs r) := by
  let K := uniformBound 5
  have hK : 1 ≤ K := uniformBound_positive 5
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hK
  have hC : 0 < 4 * (K : ℝ)^3 := by positivity
  have hCert := local_cert_at_uniformBound rels W S 5 hRel hW
  have h := combined_certificate_error rels W S Z ν hν hZ K
    (fun s => (hCert s).1) (fun s => (hCert s).2)
  simp only [old_defect_eq rels W Z hZ, marked_defect_eq rels W Z hZ,
    flip_defect_eq rels W Z] at h
  have hEq (r : GlobalRow rels W) :
      globalRowError rels W S Z r =
        rowDefect Z (globalSlot rels W S r) ((layout rels W).rhs r) :=
    rowRelators_eq_defect Z hZ _ _
  simp only [hEq] at h
  exact gap_from_certificate
    (HaltingGroupWitness.value (originalU rels W Z) W)
    (oldZ rels W Z (HaltingGroupWitness.a I))
    (oldZ rels W Z (HaltingGroupWitness.j I))
    (markerT rels W Z) δ _ _ _ hδ hC
    (Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast (hν k).le) (sq_nonneg _))
    hMean h

open HaltingLCS.WeightedRowCopy
open HaltingLCS.ExplicitCompiler

/-- The exact ceiling multiplicities preserve at least half of every
nonnegative weighted error. No minimum relator probability is needed. -/
theorem copied_operator_gap (hν₁ : ∑ r, ν r = 1) (δ : ℝ) (hδ : 0 < δ)
    (S : LocalSlots rels W) (Z : GlobalVar rels W → U d)
    (hZ : ∀ v, Z v * Z v = 1)
    (hRel : ∀ r, (rels r).length ≤ 5) (hW : W.length ≤ 5)
    (hMean : 1 / 2 ≤ hsDistance (HaltingGroupWitness.value (originalU rels W Z) W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) * hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2) :
    min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3) <
      (∑ t : uniformRow rels W ν,
        rowDefect Z (globalSlot rels W S t.1) ((layout rels W).rhs t.1)) /
          Fintype.card (uniformRow rels W ν) := by
  classical
  letI := uniformRowNonempty rels W ν hν
  letI : Nonempty (GlobalRow rels W) := ⟨(Classical.choice (inferInstance :
    Nonempty (uniformRow rels W ν))).1⟩
  let e (r : GlobalRow rels W) := rowDefect Z (globalSlot rels W S r) ((layout rels W).rhs r)
  have h := weighted_operator_gap rels W ν hν δ hδ S Z hZ hRel hW hMean
  have he (r : GlobalRow rels W) : 0 ≤ e r := rowDefect_nonneg _ _ _
  have hMarg (r : GlobalRow rels W) :
      1 / 2 * (rowWeightRat rels W ν r : ℝ) ≤
        (multiplicity (copyWeight rels W ν) r : ℝ) /
          Fintype.card (uniformRow rels W ν) := by
    rw [← copyWeight_realValue rels W ν hν]
    exact half_marginal (copyWeight rels W ν) (copyWeight_den_pos rels W ν)
      (copyWeight_normalized rels W ν hν hν₁) r
  have hCopy := weighted_le_copy_mean (multiplicity (copyWeight rels W ν))
    (fun r => (rowWeightRat rels W ν r : ℝ)) e he hMarg
    (fun t => e t.1) (fun _ => le_rfl)
  change _ < (∑ t : uniformRow rels W ν, e t.1) / _
  refine lt_of_lt_of_le ?_ hCopy
  have hEqC : min (δ/2) (1/16) / (8 * (uniformBound 5 : ℝ)^3) =
      1 / 2 * (min (δ/2) (1/16) / (4 * (uniformBound 5 : ℝ)^3)) := by ring
  rw [hEqC]
  exact mul_lt_mul_of_pos_left h (by norm_num)

omit hν in
/-- The exact support of a glued row is the image of its local support.
This equivalence transfers an arbitrary literal occurrence ordering back
to the local compiler, without assuming a canonical slot ordering. -/
private def localSupportEquiv (r : GlobalRow rels W) :
    {x // x ∈ (localLayout rels W r.1).support r.2} ≃
      {x // x ∈ (layout rels W).support r} :=
  Equiv.ofBijective (fun x => ⟨localEmbedding rels W r.1 x.val,
    Finset.mem_map.mpr ⟨_, x.property, rfl⟩⟩) ⟨
    fun _ _ h => Subtype.ext ((localEmbedding rels W r.1).injective
      (congrArg Subtype.val h)),
    fun y => by
      have hy : y.val ∈ ((localLayout rels W r.1).support r.2).map
          (localEmbedding rels W r.1) := y.property
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

/-- Any ordering of the variables in every emitted occurrence is allowed.
For each original row choose the copy of least defect, and apply the preceding
bound to its ordering. This avoids any assumption about the literal compiler's
sorting or the agreement of orderings across duplicate copies. -/
theorem copied_operator_gap_any_order (hν₁ : ∑ r, ν r = 1) (δ : ℝ) (hδ : 0 < δ)
    (L : ∀ t : uniformRow rels W ν,
      Fin 3 ≃ {j // j ∈ (uniformLayout rels W ν).support t})
    (Z : GlobalVar rels W → U d) (hZ : ∀ v, Z v * Z v = 1)
    (hRel : ∀ r, (rels r).length ≤ 5) (hW : W.length ≤ 5)
    (hMean : 1 / 2 ≤ hsDistance (HaltingGroupWitness.value (originalU rels W Z) W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) * hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2) :
    min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3) <
      (∑ t : uniformRow rels W ν,
        rowDefect Z (fun j => (L t j).val) ((uniformLayout rels W ν).rhs t)) /
          Fintype.card (uniformRow rels W ν) := by
  classical
  letI := uniformRowNonempty rels W ν hν
  letI : Nonempty (GlobalRow rels W) := ⟨(Classical.choice (inferInstance :
    Nonempty (uniformRow rels W ν))).1⟩
  let e (t : uniformRow rels W ν) := rowDefect Z (fun j => (L t j).val)
    ((uniformLayout rels W ν).rhs t)
  have hn (r : GlobalRow rels W) : 0 < multiplicity (copyWeight rels W ν) r :=
    multiplicity_pos _ r (copyWeight_den_pos rels W ν r) (copyWeight_num_pos rels W ν hν r)
  have hchoose (r : GlobalRow rels W) : ∃ k : Fin (multiplicity (copyWeight rels W ν) r),
      ∀ i : Fin (multiplicity (copyWeight rels W ν) r), e ⟨r,k⟩ ≤ e ⟨r,i⟩ := by
    letI : Nonempty (Fin (multiplicity (copyWeight rels W ν) r)) := ⟨⟨0,hn r⟩⟩
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin (multiplicity (copyWeight rels W ν) r) => e ⟨r,k⟩) Finset.univ_nonempty
    exact ⟨k,fun i => hk i (Finset.mem_univ i)⟩
  choose pick hpick using hchoose
  let S : LocalSlots rels W := fun s x =>
    (L ⟨⟨s,x⟩,pick ⟨s,x⟩⟩).trans (localSupportEquiv rels W ⟨s,x⟩).symm
  have hS (r : GlobalRow rels W) (j : Fin 3) :
      globalSlot rels W S r j = (L ⟨r,pick r⟩ j).val := by
    change (localSupportEquiv rels W r
      ((localSupportEquiv rels W r).symm (L ⟨r,pick r⟩ j))).val = _
    let x : {x // x ∈ (layout rels W).support r} := L ⟨r,pick r⟩ j
    exact congrArg Subtype.val ((localSupportEquiv rels W r).apply_symm_apply x)
  have h := copied_operator_gap rels W ν hν hν₁ δ hδ S Z hZ hRel hW hMean
  have hcard : (0 : ℝ) < Fintype.card (uniformRow rels W ν) := by exact_mod_cast Fintype.card_pos
  apply h.trans_le
  apply div_le_div_of_nonneg_right _ hcard.le
  apply Finset.sum_le_sum
  intro t _
  have hh : globalSlot rels W S t.1 = fun j => (L ⟨t.1,pick t.1⟩ j).val := funext (hS t.1)
  rw [hh]
  exact hpick t.1 t.2

end
end HaltingLCS.NativeRevisionOperator

#print axioms HaltingLCS.NativeRevisionOperator.rowRelators_eq_defect
#print axioms HaltingLCS.NativeRevisionOperator.weighted_operator_gap
#print axioms HaltingLCS.NativeRevisionOperator.copied_operator_gap
#print axioms HaltingLCS.NativeRevisionOperator.copied_operator_gap_any_order

