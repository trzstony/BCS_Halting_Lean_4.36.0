module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseConcreteGroup
public import Papers.LowTotalDegree.BCSHalting.CVYBaseLawSupport
public import Papers.LowTotalDegree.BCSHalting.CVYBaseResourceUpper
public import Papers.LowTotalDegree.BCSHalting.CVYFullAugmentationGroup
import Mathlib.Tactic

/-! Align the cleaned positive PMF support with the bounded-length group
presentation on its actual generator subtype. Dropping raw freely trivial
words does not alter the normal closure, even after restricting labels. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset Matrix CVY CVYFullWordWalk CVYFullTerminalSupport
open CVYFullAugmentationGroup CVYFullSpectralAmbientSlice CVYFullRetainedScore
open scoped Matrix.Norms.Frobenius BigOperators

variable {k : ℕ}

theorem restrictFree_eq_canonical (S : Finset (Binary k)) (r : BaseWord k) :
    restrictFree S r = canonical (restrictRelator S r) := by
  have h := lift_restrictFree (FreeGroup.of : ↑S → FreeGroup (↑S)) r
  rw [FreeGroup.lift_of_apply, ← eval_restrictRelator] at h
  exact h

theorem restrictFree_eq_lift (S : Finset (Binary k)) (r : BaseWord k) :
    restrictFree S r = FreeGroup.lift (extendBaseAssignment (FreeGroup.of : ↑S → FreeGroup (↑S)))
      (freeRelator r) := by
  rw [freeRelator_eval, ← lift_restrictFree, FreeGroup.lift_of_apply]

theorem restrictRelator_length_le (S : Finset (Binary k)) (r : BaseWord k) :
    (restrictRelator S r).length ≤ r.length := List.length_filterMap_le _ _

section Concrete

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

abbrev concreteGenerator (J : ℕ) : Type := ↑(baseGenerators (concreteInitialVectors k) J)

local notation "S" J => concreteGenerator k J

/-- The finite index is the literal support of the actual cleaned law. -/
def concreteCleanSet (hk : 0 < k) (J : ℕ) : Finset (ShortWord k) := by
  classical
  exact univ.filter fun r => r ∈ (concreteBaseLaw k hk J).support

abbrev concreteCleanIndex (hk : 0 < k) (J : ℕ) := ↑(concreteCleanSet k hk J)

theorem mem_concreteCleanSet (hk : 0 < k) (J : ℕ) (r : ShortWord k) :
    r ∈ concreteCleanSet k hk J ↔ r ∈ (concreteBaseLaw k hk J).support := by
  classical
  simp only [concreteCleanSet, mem_filter, mem_univ, true_and]

theorem concreteCleanIndex_support (hk : 0 < k) (J : ℕ) (r : concreteCleanIndex k hk J) :
    r.val ∈ (concreteBaseLaw k hk J).support :=
  (mem_concreteCleanSet k hk J r.val).mp r.property

def concreteCleanWord (hk : 0 < k) (J : ℕ) (r : concreteCleanIndex k hk J) : Word (S J) :=
  restrictRelator (baseGenerators (concreteInitialVectors k) J) (shortList r.val)

def concreteCleanWeight (hk : 0 < k) (J : ℕ) (r : concreteCleanIndex k hk J) : ℝ :=
  (concreteBaseLaw k hk J r.val).toReal

theorem concreteCleanWeight_pos (hk : 0 < k) (J : ℕ) (r : concreteCleanIndex k hk J) :
    0 < concreteCleanWeight k hk J r :=
  concreteBaseLaw_positive_weight k hk J r.val (concreteCleanIndex_support k hk J r)

theorem concreteClean_expect (hk : 0 < k) (J : ℕ) (f : ShortWord k → ℝ) :
    (∑ r : concreteCleanIndex k hk J, concreteCleanWeight k hk J r * f r.val) =
      bitRealExpect (concreteBaseLaw k hk J) f := by
  classical
  let p := concreteBaseLaw k hk J
  change (∑ r : ↑(concreteCleanSet k hk J), (p r.val).toReal * f r.val) =
    ∑ r, (p r).toReal * f r
  rw [Finset.sum_coe_sort (concreteCleanSet k hk J) (fun r : ShortWord k => (p r).toReal * f r),
    concreteCleanSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r ∈ p.support
  · exact ite_eq_left hr
  · have hp : p r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    rw [ite_eq_right hr, hp, ENNReal.toReal_zero, zero_mul]

theorem concreteCleanWeight_total (hk : 0 < k) (J : ℕ) :
    (∑ r : concreteCleanIndex k hk J, concreteCleanWeight k hk J r) = 1 := by
  classical
  let p := concreteBaseLaw k hk J
  have hSum : (∑ r : ShortWord k, p r) = 1 :=
    (tsum_fintype (fun r : ShortWord k => p r)).symm.trans p.tsum_coe
  have hAll : (∑ r : ShortWord k, (p r).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (s := (univ : Finset (ShortWord k))) (f := fun r => p r)
      (fun r _ => p.apply_ne_top r), hSum, ENNReal.toReal_one]
  have hh := concreteClean_expect k hk J (fun _ => 1)
  simp only [bitRealExpect, mul_one] at hh
  exact hh.trans hAll

theorem clean_word_length (hk : 0 < k) (J : ℕ) (r : concreteCleanIndex k hk J) :
    (concreteCleanWord k hk J r).length ≤ 4 :=
  (restrictRelator_length_le _ _).trans (shortList_length r.val)

omit [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)] in
theorem forget_restrict_of_uses {T : Finset (Binary k)} (r : BaseWord k) (h : usesGenerators T r) :
    (restrictRelator T r).map (fun a => (a.1.val, a.2)) = r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha : a.1 ∈ T := h a (List.mem_cons_self ..)
    have hr : usesGenerators T r := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases a with ⟨v, b⟩
    simp only [restrictRelator, List.filterMap_cons, ha, dite_eq_left, List.map_cons]
    exact congrArg (List.cons (v, b)) (ih hr)

theorem clean_word_uses (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) (r : concreteCleanIndex k hk J) :
    usesGenerators (baseGenerators (concreteInitialVectors k) J) (shortList r.val) := by
  have hs := concreteCleanIndex_support k hk J r
  have hr := ((concreteBaseLaw_support_iff k hk J hJ r.val).mp hs).1
  exact relationSet_uses _ hJ _ (concreteParitySet_uses k hk J) _ hr

theorem clean_word_nonempty (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) (r : concreteCleanIndex k hk J) :
    concreteCleanWord k hk J r ≠ [] := by
  intro h
  have hh := forget_restrict_of_uses k (shortList r.val) (clean_word_uses k hk J hJ r)
  change (concreteCleanWord k hk J r).map _ = _ at hh
  rw [h, List.map_nil] at hh
  exact concreteBaseLaw_nonempty_word k hk J r.val (concreteCleanIndex_support k hk J r) hh.symm

theorem concreteClean_card (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    Fintype.card (concreteCleanIndex k hk J) ≤ 5 * (2 * Fintype.card (S J)) ^ 4 := by
  let code (r : concreteCleanIndex k hk J) :=
    shortWordCode (concreteCleanWord k hk J r) (clean_word_length k hk J r)
  have hCode : Function.Injective code := by
    intro r s he
    have hp := congrArg (fun q : Σ d : Fin 5, Fin d.val → Letter (S J) => List.ofFn q.2) he
    change List.ofFn (shortWordCode (concreteCleanWord k hk J r) _).2 =
      List.ofFn (shortWordCode (concreteCleanWord k hk J s) _).2 at hp
    rw [shortWordCode_decode, shortWordCode_decode] at hp
    have hr := forget_restrict_of_uses k (shortList r.val) (clean_word_uses k hk J hJ r)
    have hs := forget_restrict_of_uses k (shortList s.val) (clean_word_uses k hk J hJ s)
    change (concreteCleanWord k hk J r).map _ = _ at hr
    change (concreteCleanWord k hk J s).map _ = _ at hs
    rw [hp, hs] at hr
    exact Subtype.ext (shortList_injective hr.symm)
  let _ : Nonempty (S J) := ⟨⟨standard ⟨0, hk⟩, standard_mem_base _ hJ _⟩⟩
  exact (Fintype.card_le_of_injective code hCode).trans (short_word_space_card (S J))

theorem concreteClean_poly (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    Fintype.card (S J) + Fintype.card (concreteCleanIndex k hk J) ≤
      (k + 1) ^ (4 * ((6 * 862 + 2 * J + 2) + 1) + 4) := by
  refine generator_word_count_poly _ _ _ _ hk ?_ (concreteClean_card k hk J hJ)
  rw [Fintype.card_coe]
  exact concreteBase_generator_poly k hk J

theorem clean_square_present (hk : 0 < k) (J : ℕ) (s : S J) :
    ∃ r : concreteCleanIndex k hk J, concreteCleanWord k hk J r = square s := by
  have hne : s.val ≠ 0 :=
    fun h => zero_not_mem_base (concreteInitialVectors k) J (h ▸ s.property)
  let hlen : (squareWord s.val).length ≤ 4 := (squareWord_length _).trans (by decide)
  let r : concreteCleanIndex k hk J :=
    ⟨shortWord (squareWord s.val) hlen,
      (mem_concreteCleanSet k hk J _).mpr (concreteBaseLaw_square k hk J s.val s.property)⟩
  refine ⟨r, ?_⟩
  change restrictRelator _ (shortList r.val) = _
  have hr : shortList r.val = squareWord s.val := shortList_shortWord (squareWord s.val) hlen
  rw [hr]
  simp only [squareWord, vectorLetter, ite_eq_right hne, List.singleton_append, restrictRelator,
    List.filterMap_cons, s.property, dite_eq_left, List.filterMap_nil, square]

theorem clean_normalClosure (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    Subgroup.normalClosure (oldRelators (concreteCleanWord k hk J)) =
      Subgroup.normalClosure (basePresentedRelators (concreteInitialVectors k) J
        (concreteParitySet k hk)) := by
  let Raw := basePresentedRelators (concreteInitialVectors k) J (concreteParitySet k hk)
  let Clean := oldRelators (concreteCleanWord k hk J)
  change Subgroup.normalClosure Clean = Subgroup.normalClosure Raw
  refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro a ⟨r, rfl⟩
    have hs := concreteCleanIndex_support k hk J r
    refine ⟨shortList r.val, ((concreteBaseLaw_support_iff k hk J hJ r.val).mp hs).1, ?_⟩
    exact restrictFree_eq_canonical _ _
  · rintro a ⟨w, hw, rfl⟩
    by_cases hf : freeRelator w = 1
    · rw [restrictFree_eq_lift, hf, map_one]
      exact Subgroup.one_mem _
    · let t := shortWord w (relationSet_length _ _ _ (concreteParitySet_length k hk) hw)
      have ht : shortList t = w := shortList_shortWord _ _
      have hs : t ∈ (concreteBaseLaw k hk J).support := by
        apply (concreteBaseLaw_support_iff k hk J hJ t).mpr
        rw [ht]
        exact ⟨hw, hf⟩
      let r : concreteCleanIndex k hk J := ⟨t, (mem_concreteCleanSet k hk J t).mpr hs⟩
      apply Subgroup.subset_normalClosure
      refine ⟨r, ?_⟩
      change canonical (restrictRelator _ (shortList t)) = _
      rw [ht, ← restrictFree_eq_canonical]

theorem clean_identification (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ e : PresentedGroup (oldRelators (concreteCleanWord k hk J)) ≃* Multiplicative (Binary k),
      ∀ s, e (PresentedGroup.of s) = label k s.val := by
  obtain ⟨e, he⟩ := concreteBase_identification k hk J hJ
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (clean_normalClosure k hk J hJ)).trans e, ?_⟩
  intro s
  change e (QuotientGroup.quotientMulEquivOfEq (clean_normalClosure k hk J hJ)
    (QuotientGroup.mk (FreeGroup.of s))) = _
  have h := QuotientGroup.quotientMulEquivOfEq_mk (clean_normalClosure k hk J hJ) (FreeGroup.of s)
  exact (congrArg e h).trans (he s)

/-- A concrete estimate on the original ambient-label assignment
is the exact bounded-length input for coefficient-one augmentation. -/
theorem clean_baseBound (hk : 0 < k) (J : ℕ) (C₁ : ℝ)
    (h : ∀ (r : ℕ), 0 < r → ∀ (U : Binary k → unitary (Matrix (Fin r) (Fin r) ℂ)),
      U 0 = 1 →
        ∃ π : Multiplicative (Binary k) →* unitary (Matrix (Fin r) (Fin r) ℂ),
          (𝔼 s : S J, hsSq ((U s.val : Matrix (Fin r) (Fin r) ℂ) -
            (π (label k s.val) : Matrix (Fin r) (Fin r) ℂ))) ≤
              C₁ * bitRealExpect (concreteBaseLaw k hk J) (wordDefect U)) :
    BaseBound (fun s : S J => s.val) (concreteCleanWord k hk J)
      (concreteCleanWeight k hk J) C₁ := by
  apply baseBound_of_normalized
  intro r hr U
  let V := extendBaseAssignment U
  have h0 : V 0 = 1 := by
    exact dite_eq_right (zero_not_mem_base (concreteInitialVectors k) J)
  obtain ⟨π, hp⟩ := h r hr V h0
  refine ⟨π, ?_⟩
  have hV (s : S J) : V s.val = U s := dite_eq_left s.property
  simp only [hV, Fintype.expect_eq_sum_div_card, hsSq] at hp
  rw [← concreteClean_expect k hk J] at hp
  have heq : (∑ t : concreteCleanIndex k hk J,
      concreteCleanWeight k hk J t * wordDefect V t.val) =
      ∑ t : concreteCleanIndex k hk J, concreteCleanWeight k hk J t *
        normSq ((eval (A := unitary (Matrix (Fin r) (Fin r) ℂ)) U
          (concreteCleanWord k hk J t) : Matrix (Fin r) (Fin r) ℂ) - 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [wordDefect, ← eval_restrictRelator U]
    rfl
  rw [heq] at hp
  exact hp

end Concrete

end Papers.LowTotalDegree.BCSHalting.CVYBase
