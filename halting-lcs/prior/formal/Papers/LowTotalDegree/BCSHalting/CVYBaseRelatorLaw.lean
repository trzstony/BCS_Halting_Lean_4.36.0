module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseConcreteParity
public import Papers.LowTotalDegree.BCSHalting.CVYBaseWeightLaw
public import Papers.LowTotalDegree.BCSHalting.CVYBaseInitial
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-! Exact four-branch bounded-word probability law, with freely trivial
mass sent to the fixed square. The mask branches are inherited unchanged
from the concrete bit test PMF. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVY CVYFullWordWalk
open scoped BigOperators Matrix.Norms.Frobenius

abbrev ShortWord (k : ℕ) := Σ n : Fin 5, Fin n.val → Letter (Binary k)

variable {k : ℕ}

def shortWord (r : BaseWord k) (h : r.length ≤ 4) : ShortWord k :=
  ⟨⟨r.length, Nat.lt_succ_of_le h⟩, r.get⟩

def shortList (r : ShortWord k) : BaseWord k := List.ofFn r.2

@[simp]
theorem shortList_shortWord (r : BaseWord k) (h : r.length ≤ 4) :
    shortList (shortWord r h) = r :=
  List.ofFn_get _

theorem shortList_length (r : ShortWord k) : (shortList r).length ≤ 4 := by
  rw [shortList, List.length_ofFn]
  exact Nat.le_of_lt_succ r.1.isLt

def shortFixed (hk : 0 < k) : ShortWord k :=
  shortWord (squareWord (standard ⟨0, hk⟩)) ((squareWord_length _).trans (by decide))

/-- FreeGroup uses true for a positive generator, opposite to
the word-walk sign tag. -/
def freeRelator (r : BaseWord k) : FreeGroup (Binary k) :=
  FreeGroup.mk (r.map flip)

theorem freeRelator_eval {G : Type} [Group G] (U : Binary k → G) (r : BaseWord k) :
    FreeGroup.lift U (freeRelator r) = eval U r := by
  rw [freeRelator, FreeGroup.lift_mk, eval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rcases a with ⟨v, b⟩
  cases b <;> rfl

def transferTrivial (hk : 0 < k) (r : ShortWord k) : ShortWord k :=
  if freeRelator (shortList r) = 1 then shortFixed hk else r

variable {D : Type} [Fintype D] [DecidableEq D]
local notation "Mat" => Matrix D D ℂ

def wordDefect (U : Binary k → unitary Mat) (r : ShortWord k) : ℝ :=
  hsSq ((eval U (shortList r)).val - 1)

theorem wordDefect_nonneg (U : Binary k → unitary Mat) (r : ShortWord k) : 0 ≤ wordDefect U r :=
  hsSq_nonneg _

theorem wordDefect_transfer_le (hk : 0 < k) (U : Binary k → unitary Mat) (r : ShortWord k) :
    wordDefect U r ≤ wordDefect U (transferTrivial hk r) := by
  unfold transferTrivial
  split
  · rename_i ht
    have he : eval U (shortList r) = (1 : unitary Mat) := by
      rw [← freeRelator_eval, ht, map_one]
    rw [wordDefect, he]
    change hsSq ((1 : Mat) - 1) ≤ _
    rw [sub_self]
    simpa only [hsSq, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] using
      wordDefect_nonneg U (shortFixed hk)
  · exact le_rfl

/-- The expectation of the genuine final probability law can only
increase when the freely trivial words are reassigned. -/
theorem wordDefect_expect_transfer_le (hk : 0 < k) (U : Binary k → unitary Mat)
    (p : PMF (ShortWord k)) :
    bitRealExpect p (wordDefect U) ≤
      bitRealExpect (p.map (transferTrivial hk)) (wordDefect U) := by
  rw [bitRealExpect_map, bitRealExpect, bitRealExpect]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (wordDefect_transfer_le hk U r)
    ENNReal.toReal_nonneg

section Masks

variable (k : ℕ)

theorem actualParityWord_length {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype W] [DecidableEq W] (f : Binary k →ₗ[Bit] Bits I)
    (g : Binary k →ₗ[Bit] Bits J) (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W)
    (w : Bits W) (t : Bits I) (u : Bits J) :
    (actualParityWord k f g L R w t u).length ≤ 4 :=
  parityWord_length ..

def maskWordLaw {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W) : PMF (ShortWord k) :=
  (bitUniform (Bits W)).bind fun w => (bitUniform (Bits I)).bind fun t =>
    (bitUniform (Bits J)).map fun u => shortWord (actualParityWord k f g L R w t u)
      (actualParityWord_length k f g L R w t u)

theorem maskWordLaw_support {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype W] [DecidableEq W]
    (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W)
    (x : ShortWord k) (hx : x ∈ (maskWordLaw k f g L R).support) :
    ∃ w t u, shortList x = actualParityWord k f g L R w t u := by
  unfold maskWordLaw at hx
  obtain ⟨w, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨t, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact ⟨w, t, u, shortList_shortWord _ _⟩

end Masks

section Concrete

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

def comparisonWordLaw : BitTest F₀ k M₀ S₀ → PMF (ShortWord k)
  | .inl (a, b, t) => maskWordLaw k (linearAlice k a) (linearBobField k b)
      (linearScalarRead k t) LinearMap.id
  | .inr (a, i) => maskWordLaw k (linearAlice k a) (linearBobBit k i)
      (linearBitRead k) LinearMap.id

def parityWordLaw (hk : 0 < k) : PMF (ShortWord k) :=
  (concreteBitTestLaw 3200 k hk).bind (comparisonWordLaw k)

theorem parityWordLaw_mean (hk : 0 < k) (U : Binary k → unitary Mat) :
    bitRealExpect (parityWordLaw k hk) (wordDefect U) = initialParityDefect k hk U := by
  rw [parityWordLaw, bitRealExpect_bind, initialParityDefect]
  congr 1
  funext t
  rcases t with ⟨a, b, t⟩ | ⟨a, i⟩ <;>
    simp only [comparisonWordLaw, maskWordLaw, bitRealExpect_bind, bitRealExpect_map,
      bitRealExpect_uniform, comparisonWordMean, Function.comp_apply, wordDefect]
  all_goals
    refine expect_congr rfl fun w _ => expect_congr rfl fun t _ => expect_congr rfl fun u _ => ?_
    rw [shortList_shortWord]

end Concrete

theorem prefixRelator_length {initial : Finset (Binary k)} {r : BaseWord k}
    (hr : r ∈ prefixRelators initial) : r.length ≤ 4 := by
  obtain ⟨v, _, hm⟩ := mem_biUnion.mp hr
  obtain ⟨i, _, rfl⟩ := mem_image.mp hm
  exact (additionWord_length ..).trans (by decide)

def shortPrefixSet (initial : Finset (Binary k)) : Finset (ShortWord k) :=
  (prefixRelators initial).attach.image fun r => shortWord r.val (prefixRelator_length r.property)

def uniformShortOr (s : Finset (ShortWord k)) (fixed : ShortWord k) : PMF (ShortWord k) :=
  if h : s.Nonempty then
    letI : Nonempty ↑s := ⟨⟨h.choose, h.choose_spec⟩⟩
    (bitUniform ↑s).map Subtype.val
  else PMF.pure fixed

abbrev splitHeight (k J : ℕ) := ↑(Icc 2 (min J k))

theorem splitWord_length_four (v : Binary k) (i : Fin k) : (splitWord v i).length ≤ 4 :=
  (additionWord_length ..).trans (by decide)

def splitWordLaw (hk : 0 < k) (J : ℕ) : PMF (ShortWord k) :=
  if h : (Icc 2 (min J k)).Nonempty then
    letI : Nonempty (splitHeight k J) := ⟨⟨h.choose, h.choose_spec⟩⟩
    (bitUniform (splitHeight k J)).bind fun j =>
      let hh := mem_Icc.mp j.property
      letI : Nonempty (splitIndex k j.val) := by
        obtain ⟨v⟩ := weightSlice_nonempty (hh.2.trans (min_le_right ..))
        have hs : (support v.val).Nonempty := card_pos.mp (by
          change 0 < weight v.val
          rw [v.property]
          omega)
        exact ⟨⟨v, ⟨hs.choose, hs.choose_spec⟩⟩⟩
      (bitUniform (splitIndex k j.val)).map fun x =>
        shortWord (splitWord x.1.val x.2.val) (splitWord_length_four _ _)
  else PMF.pure (shortFixed hk)

def rawFourLaw (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k)) (p : PMF (ShortWord k))
    (allRelators : Finset (ShortWord k)) : PMF (ShortWord k) :=
  (bitUniform (Fin 4)).bind fun i =>
    if i = 0 then p else if i = 1 then uniformShortOr (shortPrefixSet initial) (shortFixed hk)
    else if i = 2 then splitWordLaw hk J else uniformShortOr allRelators (shortFixed hk)

def finalFourLaw (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k)) (p : PMF (ShortWord k))
    (allRelators : Finset (ShortWord k)) : PMF (ShortWord k) :=
  (rawFourLaw hk J initial p allRelators).map (transferTrivial hk)

theorem rawFourLaw_mean (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (U : Binary k → unitary Mat) :
    bitRealExpect (rawFourLaw hk J initial p allRelators) (wordDefect U) =
      (bitRealExpect p (wordDefect U) +
        bitRealExpect (uniformShortOr (shortPrefixSet initial) (shortFixed hk)) (wordDefect U) +
        bitRealExpect (splitWordLaw hk J) (wordDefect U) +
        bitRealExpect (uniformShortOr allRelators (shortFixed hk)) (wordDefect U)) / 4 := by
  rw [rawFourLaw, bitRealExpect_bind, bitRealExpect_uniform, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_succ]
  ring

theorem wordDefect_mean_nonneg (p : PMF (ShortWord k)) (U : Binary k → unitary Mat) :
    0 ≤ bitRealExpect p (wordDefect U) :=
  sum_nonneg fun r _ => mul_nonneg ENNReal.toReal_nonneg (wordDefect_nonneg U r)

theorem fourLaw_controls_parity (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (U : Binary k → unitary Mat) :
    bitRealExpect p (wordDefect U) ≤
      4 * bitRealExpect (finalFourLaw hk J initial p allRelators) (wordDefect U) := by
  have h := wordDefect_expect_transfer_le hk U (rawFourLaw hk J initial p allRelators)
  rw [← finalFourLaw, rawFourLaw_mean] at h
  linarith [wordDefect_mean_nonneg (uniformShortOr (shortPrefixSet initial) (shortFixed hk)) U,
    wordDefect_mean_nonneg (splitWordLaw hk J) U,
    wordDefect_mean_nonneg (uniformShortOr allRelators (shortFixed hk)) U]

theorem fourLaw_controls_prefix (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (U : Binary k → unitary Mat) :
    bitRealExpect (uniformShortOr (shortPrefixSet initial) (shortFixed hk)) (wordDefect U) ≤
      4 * bitRealExpect (finalFourLaw hk J initial p allRelators) (wordDefect U) := by
  have h := wordDefect_expect_transfer_le hk U (rawFourLaw hk J initial p allRelators)
  rw [← finalFourLaw, rawFourLaw_mean] at h
  linarith [wordDefect_mean_nonneg p U, wordDefect_mean_nonneg (splitWordLaw hk J) U,
    wordDefect_mean_nonneg (uniformShortOr allRelators (shortFixed hk)) U]

theorem fourLaw_controls_split (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (U : Binary k → unitary Mat) :
    bitRealExpect (splitWordLaw hk J) (wordDefect U) ≤
      4 * bitRealExpect (finalFourLaw hk J initial p allRelators) (wordDefect U) := by
  have h := wordDefect_expect_transfer_le hk U (rawFourLaw hk J initial p allRelators)
  rw [← finalFourLaw, rawFourLaw_mean] at h
  linarith [wordDefect_mean_nonneg p U,
    wordDefect_mean_nonneg (uniformShortOr (shortPrefixSet initial) (shortFixed hk)) U,
    wordDefect_mean_nonneg (uniformShortOr allRelators (shortFixed hk)) U]

private theorem uniformShortOr_individual (S : Finset (ShortWord k)) (fixed r : ShortWord k)
    (hr : r ∈ S) (f : ShortWord k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    f r ≤ S.card * bitRealExpect (uniformShortOr S fixed) f := by
  have hne : S.Nonempty := ⟨r, hr⟩
  rw [uniformShortOr, dite_eq_left hne, bitRealExpect_map]
  rw [@bitRealExpect_uniform (↑S) _ ⟨⟨r, hr⟩⟩]
  have h := Fintype.card_mul_expect (fun w : ↑S => f w.val)
  rw [Fintype.card_coe] at h
  change f r ≤ S.card * (𝔼 w : ↑S, f w.val)
  rw [h]
  exact single_le_sum (fun w _ => hf w.val) (mem_univ (⟨r, hr⟩ : ↑S))

theorem prefixLaw_individual (hk : 0 < k) (U : Binary k → unitary Mat)
    (initial : Finset (Binary k)) (v : Binary k) (hv : v ∈ initial) (i : Fin k)
    (hi : i ∈ support v) :
    hsSq ((eval U (prefixWord v i)).val - 1) ≤
      (prefixRelators initial).card *
        bitRealExpect (uniformShortOr (shortPrefixSet initial) (shortFixed hk)) (wordDefect U) := by
  let r := prefixWord v i
  have hr : r ∈ prefixRelators initial :=
    mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨i, hi, rfl⟩⟩
  let s := shortWord r (prefixRelator_length hr)
  have hs : s ∈ shortPrefixSet initial :=
    mem_image.mpr ⟨⟨r, hr⟩, mem_attach _ _, rfl⟩
  have hcard : (shortPrefixSet initial).card ≤ (prefixRelators initial).card :=
    card_image_le.trans_eq card_attach
  have hws : wordDefect U s = hsSq ((eval U (prefixWord v i)).val - 1) := by
    unfold wordDefect s r
    rw [shortList_shortWord]
  rw [← hws]
  refine (uniformShortOr_individual (shortPrefixSet initial) (shortFixed hk) s hs
    (wordDefect U) (wordDefect_nonneg U)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (wordDefect_mean_nonneg _ U)

section ExactBase

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

/-- Distinct parity words occurring in the support of the exact mask law. -/
def concreteParitySet (hk : 0 < k) : Finset (BaseWord k) := by
  classical
  exact ((univ : Finset (ShortWord k)).filter fun r => r ∈ (parityWordLaw k hk).support).image
    shortList

/-- Each raw parity word has exactly zero defect in the intended
binary vector group, using the perfect linear comparison identities. -/
theorem concreteParitySet_valid (hk : 0 < k) (r : BaseWord k) (hr : r ∈ concreteParitySet k hk) :
    eval (label k) r = 1 := by
  classical
  unfold concreteParitySet at hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  have hm := (mem_filter.mp hx).2
  unfold parityWordLaw at hm
  obtain ⟨test, ht, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
  rcases test with ⟨a, b, t⟩ | ⟨a, i⟩
  · unfold comparisonWordLaw at hm
    obtain ⟨w, t₁, u, he⟩ := maskWordLaw_support k _ _ _ _ x hm
    rw [he]
    apply actualParityWord_rel
    rw [LinearMap.id_comp]
    exact linearScalarRead_perfect k hk a b t ht
  · unfold comparisonWordLaw at hm
    obtain ⟨w, t, u, he⟩ := maskWordLaw_support k _ _ _ _ x hm
    rw [he]
    apply actualParityWord_rel
    rw [LinearMap.id_comp]
    exact linearBitRead_perfect k hk a i ht

theorem concreteParitySet_length (hk : 0 < k) (r : BaseWord k) (hr : r ∈ concreteParitySet k hk) :
    r.length ≤ 4 := by
  unfold concreteParitySet at hr
  obtain ⟨s, _, rfl⟩ := mem_image.mp hr
  exact shortList_length s

/-- All distinct relators of the concrete presentation before moving
freely trivial mass to the fixed square. -/
def concreteRawRelatorSet (hk : 0 < k) (J : ℕ) : Finset (ShortWord k) :=
  (relationSet (concreteInitialVectors k) J (concreteParitySet k hk)).attach.image
    fun r => shortWord r.val (relationSet_length _ _ _ (concreteParitySet_length k hk) r.property)

/-- The bounded-length base presentation's actual probability law. -/
def concreteBaseLaw (hk : 0 < k) (J : ℕ) : PMF (ShortWord k) :=
  finalFourLaw hk J (concreteInitialVectors k) (parityWordLaw k hk) (concreteRawRelatorSet k hk J)

theorem concreteBase_standard_bound [Nonempty D] (hk : 0 < k) (J : ℕ)
    (U : Binary k → unitary Mat) (h0 : U 0 = 1) :
    ∃ π : Multiplicative (Binary k) →* unitary Mat,
      (𝔼 i : Fin k, hsSq ((U (standard i) : Mat) -
        (π (Multiplicative.ofAdd (standard i)) : Mat))) ≤
          (4 * concreteBasisConstant) * bitRealExpect (concreteBaseLaw k hk J) (wordDefect U) := by
  obtain ⟨π, hπ⟩ := concreteBasisStability k hk U h0
  refine ⟨π, hπ.trans ?_⟩
  have hh := fourLaw_controls_parity hk J (concreteInitialVectors k)
    (parityWordLaw k hk) (concreteRawRelatorSet k hk J) U
  rw [parityWordLaw_mean, ← concreteBaseLaw] at hh
  have hc : 0 ≤ concreteBasisConstant := by
    unfold concreteBasisConstant cvyProbeConstant RevisedTensor.revisedConstant
      RevisedTensor.tableConstant
    positivity
  exact (mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring)

/-- The cutoff is fixed in advance, after the polynomial degree bound for
the initial comparison labels. Its numerical size is immaterial. -/
def concreteBaseHeight : ℕ := 1729

def concreteBaseScale : ℝ := 32 ^ (862 : ℕ)

set_option exponentiation.threshold 2048 in
theorem concreteInitialLabels_poly_real (hk : 0 < k) :
    ((concreteInitialVectors k).card : ℝ) ≤ concreteBaseScale * (k : ℝ) ^ (862 : ℕ) := by
  have hN : 2 * bitPaddedCount k ≤ 32 * k := by
    have hp : bitPaddedCount k ≤ 16 * k := by
      unfold bitPaddedCount
      exact max_le (by omega) (by omega)
    omega
  have hu := (concreteInitialLabels_polynomial k).trans (Nat.pow_le_pow_left hN 862)
  have hu' : ((concreteInitialVectors k).card : ℝ) ≤ ((32 * k : ℕ) : ℝ) ^ (862 : ℕ) := by
    exact_mod_cast hu
  simpa only [concreteBaseScale, Nat.cast_mul, Nat.cast_ofNat, mul_pow] using hu'

end ExactBase

end Papers.LowTotalDegree.BCSHalting.CVYBase
