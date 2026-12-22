module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseWords
public import Papers.LowTotalDegree.BCSHalting.CVYBaseFourier
public import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Tactic

/-! The exact group-theoretic mechanism of the CVY base presentation:
every exact solution extends to a representation of the binary vector
group by prescribing the commuting involutive basis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset CVYFullWordWalk

variable {k : ℕ} {G : Type} [Group G]

private theorem bitCases (a : Bit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

def basisInvolutionHom (u : G) (hu : u * u = 1) : Multiplicative Bit →* G where
  toFun a := if a.toAdd = 0 then 1 else u
  map_one' := by rfl
  map_mul' a b := by
    change (if a.toAdd + b.toAdd = 0 then 1 else u) =
      (if a.toAdd = 0 then 1 else u) * (if b.toAdd = 0 then 1 else u)
    rcases bitCases a.toAdd with ha | ha <;> rcases bitCases b.toAdd with hb | hb <;>
      simp [ha, hb, hu, (show (1 : Bit) + 1 = 0 by decide)]

def coordinateGroup (k : ℕ) : Multiplicative (Binary k) ≃* (Fin k → Multiplicative Bit) where
  toFun a i := Multiplicative.ofAdd (a.toAdd i)
  invFun a := Multiplicative.ofAdd (fun i => (a i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def homFromBasis (u : Fin k → G) (hu : ∀ i, u i * u i = 1)
    (hc : ∀ i j, Commute (u i) (u j)) : Multiplicative (Binary k) →* G :=
  (MonoidHom.noncommPiCoprod (fun i => basisInvolutionHom (u i) (hu i)) (by
    intro i j _ a b
    change Commute (if a.toAdd = 0 then 1 else u i) (if b.toAdd = 0 then 1 else u j)
    split <;> split
    · exact Commute.refl 1
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact hc i j)).comp (coordinateGroup k).toMonoidHom

theorem homFromBasis_standard (u : Fin k → G) (hu : ∀ i, u i * u i = 1)
    (hc : ∀ i j, Commute (u i) (u j)) (i : Fin k) :
    homFromBasis u hu hc (label k (standard i)) = u i := by
  have he : coordinateGroup k (label k (standard i)) =
      Pi.mulSingle i (Multiplicative.ofAdd (1 : Bit)) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      change Multiplicative.ofAdd (standard i i) = _
      rw [standard_apply_same]
    · rw [Pi.mulSingle_eq_of_ne hj]
      change Multiplicative.ofAdd (standard i j) = _
      rw [standard_apply_other hj]
      rfl
  unfold homFromBasis
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he, MonoidHom.noncommPiCoprod_mulSingle]
  change (if (1 : Bit) = 0 then (1 : G) else u i) = u i
  exact ite_eq_right (one_ne_zero : (1 : Bit) ≠ 0)

theorem additionWord_agrees (U : Binary k → G) (h0 : U 0 = 1) (a b c : Binary k)
    (h : eval U (additionWord a b c) = 1) : U a * U b = U c := by
  apply eq_of_mul_inv_eq_one
  simpa only [additionWord, eval_append, vectorLetter_sound _ h0,
    Bool.false_eq_true, ite_false, ite_true, mul_assoc] using h

private theorem squareWord_agrees (U : Binary k → G) (h0 : U 0 = 1) (a : Binary k)
    (h : eval U (squareWord a) = 1) : U a * U a = 1 := by
  simpa only [squareWord, eval_append, vectorLetter_sound _ h0, Bool.false_eq_true, ite_false]
    using h

private theorem commutatorWord_agrees (U : Binary k → G) (h0 : U 0 = 1) (a b : Binary k)
    (h : eval U (commutatorWord a b) = 1) : Commute (U a) (U b) := by
  change U a * U b = U b * U a
  apply eq_of_mul_inv_eq_one
  simpa only [commutatorWord, eval_append, vectorLetter_sound _ h0, Bool.false_eq_true,
    ite_false, ite_true, _root_.mul_inv_rev, mul_assoc] using h

theorem weight_one_standard {v : Binary k} (hv : weight v = 1) :
    ∃ i : Fin k, v = standard i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hv
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [standard_apply_same]
    apply bit_eq_one_of_ne_zero
    exact mem_support.mp (hi ▸ mem_singleton_self i)
  · rw [standard_apply_other hj]
    by_contra! hz
    have hh := mem_support.mpr hz
    rw [hi, mem_singleton] at hh
    exact hj hh

/-- Every exact solution to the concrete prefix, split, square and
commutator relations is the restriction of an exact group homomorphism.
Additional true parity words do not change this universal property. -/
theorem baseExactSolution (initial : Finset (Binary k)) {J : ℕ} (hJ : 1 ≤ J)
    (parity : Finset (BaseWord k)) (U : Binary k → G) (h0 : U 0 = 1)
    (hrel : ∀ w ∈ relationSet initial J parity, eval U w = 1) :
    ∃ ρ : Multiplicative (Binary k) →* G,
      ∀ v ∈ baseGenerators initial J, ρ (label k v) = U v := by
  let S := baseGenerators initial J
  have hs (v : Binary k) (hv : v ∈ S) : U v * U v = 1 := by
    apply squareWord_agrees U h0
    apply hrel
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v, hv, rfl⟩))
  have hc (a b : Binary k) (ha : a ∈ S) (hb : b ∈ S) : Commute (U a) (U b) := by
    apply commutatorWord_agrees U h0
    apply hrel
    exact mem_union_right _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  let u : Fin k → G := fun i => U (standard i)
  let ha (i : Fin k) := standard_mem_base initial hJ i
  let ρ := homFromBasis u (fun i => hs _ (ha i)) (fun i j => hc _ _ (ha i) (ha j))
  have hb (i : Fin k) : ρ (label k (standard i)) = U (standard i) :=
    homFromBasis_standard _ _ _ i
  have hzero : ρ (label k 0) = U 0 := by
    have h : label k 0 = 1 := rfl
    rw [h, map_one, h0]
  have hp (v : Binary k) (hv : v ∈ initial) (n : ℕ) (hn : n ≤ k) :
      ρ (label k (prefixVector v n)) = U (prefixVector v n) := by
    induction n with
    | zero => rw [prefix_zero, hzero]
    | succ n ih =>
      let i : Fin k := ⟨n, Nat.lt_of_succ_le hn⟩
      by_cases hi : i ∈ support v
      · have hr : prefixWord v i ∈ relationSet initial J parity :=
          mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨i, hi, rfl⟩⟩))))
        have he := additionWord_agrees U h0 _ _ _ (hrel _ hr)
        have hsum : label k (prefixVector v (n + 1)) =
            label k (prefixVector v n) * label k (standard i) :=
          congrArg (label k) (prefix_step_nonzero v i hi)
        rw [hsum, map_mul, ih (Nat.le_of_succ_le hn), hb]
        exact he
      · have hz : v i = 0 := by simpa only [mem_support, not_not] using hi
        have he : prefixVector v (n + 1) = prefixVector v n := by
          have he := prefix_step v i
          rwa [hz, zero_smul, add_zero] at he
        rw [he, ih (Nat.le_of_succ_le hn)]
  have hl (v : Binary k) (hv : weight v ≤ J) : ρ (label k v) = U v := by
    induction hw : weight v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hz : v = 0
      · subst v
        exact hzero
      have hpos := weight_pos_iff.mpr hz
      by_cases hone : weight v = 1
      · obtain ⟨i, rfl⟩ := weight_one_standard hone
        exact hb i
      have hsupp : (support v).Nonempty := card_pos.mp hpos
      obtain ⟨i, hi⟩ := hsupp
      have hsmall : weight (v + standard i) = n - 1 := by rw [weight_split _ _ hi, hw]
      have hle : weight v ≤ k := by
        unfold weight
        exact (card_le_univ _).trans_eq (Fintype.card_fin k)
      have hr : splitWord v i ∈ relationSet initial J parity :=
        mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨weight v, mem_Icc.mpr ⟨by omega, le_min hv hle⟩,
            mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩,
              mem_image.mpr ⟨i, hi, rfl⟩⟩⟩)))
      have he := additionWord_agrees U h0 _ _ _ (hrel _ hr)
      have hvect : standard i + (v + standard i) = v := by
        rw [← add_assoc, add_comm (standard i) v, add_assoc, vector_add_self, add_zero]
      have hvect' : label k (standard i) * label k (v + standard i) = label k v :=
        congrArg (label k) hvect
      rw [← hvect', map_mul, hb, ih (n - 1) (by omega) _ (by omega) hsmall]
      exact he
  refine ⟨ρ, fun v hv => ?_⟩
  rcases mem_union.mp hv with hpv | hlv
  · obtain ⟨w, hw, hm⟩ := mem_biUnion.mp (mem_erase.mp hpv).2
    obtain ⟨n, _, rfl⟩ := mem_image.mp hm
    exact hp w hw n.val (Nat.le_of_lt_succ n.isLt)
  · exact hl v (mem_filter.mp hlv).2.2

/-- Two homomorphisms out of the binary vector group agreeing on the
standard generators are equal, regardless of commutativity of the target. -/
theorem basisHom_ext {A B : Multiplicative (Binary k) →* G}
    (h : ∀ i, A (label k (standard i)) = B (label k (standard i))) : A = B := by
  apply MonoidHom.ext
  intro x
  let v := x.toAdd
  have hv (r : ℕ) (hr : r ≤ k) :
      A (label k (prefixVector v r)) = B (label k (prefixVector v r)) := by
    induction r with
    | zero =>
      have hzero : label k 0 = 1 := rfl
      rw [prefix_zero, hzero, map_one, map_one]
    | succ r ih =>
      let i : Fin k := ⟨r, Nat.lt_of_succ_le hr⟩
      by_cases hi : i ∈ support v
      · have hsum : label k (prefixVector v (r + 1)) =
            label k (prefixVector v r) * label k (standard i) :=
          congrArg (label k) (prefix_step_nonzero v i hi)
        rw [hsum, map_mul, map_mul, ih (Nat.le_of_succ_le hr), h]
      · have hz : v i = 0 := by simpa only [mem_support, not_not] using hi
        have he : prefixVector v (r + 1) = prefixVector v r := by
          have he := prefix_step v i
          rwa [hz, zero_smul, add_zero] at he
        rw [he, ih (Nat.le_of_succ_le hr)]
  change A (label k v) = B (label k v)
  simpa only [prefix_full] using hv k le_rfl


end Papers.LowTotalDegree.BCSHalting.CVYBase
