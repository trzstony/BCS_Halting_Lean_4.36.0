module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The path commutator and positive-split independence in Halting-LCS.tex §5.
The target is an arbitrary group. No matrix representation or Steinberg
factorization is used. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendSplits

open scoped commutatorElement

variable {G I : Type*} [Group G]

/-- The path commutator identity, using precisely the three specified
commutations, and not assuming the elements are involutions. -/
theorem path_commutator (a b c : G)
    (hac : Commute a c) (hef : Commute ⁅a, b⁆ ⁅b, c⁆)
    (hfc : Commute ⁅b, c⁆ c) :
    ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ := by
  let e := ⁅a, b⁆
  let f := ⁅b, c⁆
  change ⁅e, c⁆ = ⁅a, f⁆
  have hca : a * c * a⁻¹ = c := by rw [hac.eq, mul_inv_cancel_right]
  have hba : a * b * a⁻¹ = e * b := by simp [e, commutatorElement_def, mul_assoc]
  have hconj : a * f * a⁻¹ = f * ⁅e, c⁆ := by
    change a * ⁅b, c⁆ * a⁻¹ = _
    rw [conjugate_commutatorElement, hca, hba, commutatorElement_mul_left_eq_conj_mul]
    change e * f * e⁻¹ * ⁅e, c⁆ = f * ⁅e, c⁆
    rw [show e * f * e⁻¹ = f by rw [hef.eq, mul_inv_cancel_right]]
  have hpair : Commute f ⁅e, c⁆ := by
    rw [commutatorElement_def]
    exact ((hef.symm.mul_right hfc).mul_right hef.symm.inv_right).mul_right hfc.inv_right
  calc
    ⁅e, c⁆ = f * ⁅e, c⁆ * f⁻¹ := by rw [hpair.eq, mul_inv_cancel_right]
    _ = ⁅a, f⁆ := by rw [← hconj]; rfl

/-- A commutator of an involution commuting with that commutator is an
involution. Used after compatible commutation at the new word length. -/
theorem commutator_square (a b : G) (ha : a * a = 1)
    (h : Commute a ⁅a, b⁆) : ⁅a, b⁆ * ⁅a, b⁆ = 1 := by
  simpa [pow_two, ha] using h.commutatorElement_pow_left 2

/-- Ordered block geometry. The concrete sizes are discharged separately.
Only indices with an outgoing arrow need a block with spare indices. -/
structure Geometry (I : Type*) where
  block : I → ℕ
  spare : ∀ i l, i ≠ l → block i ≤ block l → ∀ a b c d : I,
    ∃ h : I, block h = block i ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ d

namespace Geometry

def Allowed (K : Geometry I) (i j : I) : Prop :=
  i ≠ j ∧ K.block i ≤ K.block j

def Via (K : Geometry I) (i l j : I) : Prop := K.Allowed i j ∧ K.Allowed j l

theorem allowed_trans (K : Geometry I) {i j k : I}
    (hij : K.Allowed i j) (hjk : K.Allowed j k) (hik : i ≠ k) : K.Allowed i k :=
  ⟨hik, hij.2.trans hjk.2⟩

theorem get_spare (K : Geometry I) {i l : I} (hil : K.Allowed i l)
    (a b c d : I) :
    ∃ h : I, K.block h = K.block i ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ d :=
  K.spare i l hil.1 hil.2 a b c d

theorem via_source (K : Geometry I) {i l h : I} (hil : K.Allowed i l)
    (hb : K.block h = K.block i) (hi : h ≠ i) (hl : h ≠ l) :
    K.Via i l h := ⟨⟨Ne.symm hi, by rw [hb]⟩, ⟨hl, hb.le.trans hil.2⟩⟩

theorem via_same (K : Geometry I) {i l j h : I} (hj : K.Via i l j)
    (hb : K.block h = K.block j) (hi : h ≠ i) (hl : h ≠ l) :
    K.Via i l h := ⟨⟨Ne.symm hi, hj.1.2.trans hb.ge⟩, ⟨hl, hb.le.trans hj.2.2⟩⟩

/-- Every positive split of a word of length at least three is connected to
every other by the oriented, strictly advancing cut comparisons used in
the paper. Equality is transported in either direction. -/
theorem positive_split_independent (K : Geometry I) {i l : I} (hil : K.Allowed i l)
    (n : ℕ) (hn : 3 ≤ n) {V : Type*} (value : ℕ → I → V)
    (edge : ∀ p q j k, 0 < p → p < q → q < n → K.Via i l j → K.Via i l k →
      K.Allowed j k → value p j = value q k)
    {p q : ℕ} {j k : I} (hp : 0 < p) (hpn : p < n)
    (hq : 0 < q) (hqn : q < n) (hj : K.Via i l j) (hk : K.Via i l k) :
    value p j = value q k := by
  obtain ⟨b, hb, hbi, hbl, _, _⟩ := K.get_spare hil i l i l
  have hbase := K.via_source hil hb hbi hbl
  have hone : ∀ a, K.Via i l a → K.block a = K.block i → value 1 a = value 1 b := by
    intro a ha haseq
    obtain ⟨c, hc, hci, hcl, hca, hcb⟩ := K.get_spare hil i l a b
    have hcvia := K.via_source hil hc hci hcl
    have hac : K.Allowed a c := ⟨Ne.symm hca, haseq.le.trans hc.ge⟩
    have hbc : K.Allowed b c := ⟨Ne.symm hcb, hb.le.trans hc.ge⟩
    exact (edge 1 2 a c (by omega) (by omega) (by omega) ha hcvia hac).trans
      (edge 1 2 b c (by omega) (by omega) (by omega) hbase hcvia hbc).symm
  have hlater : ∀ t a, 1 < t → t < n → K.Via i l a → value t a = value 1 b := by
    intro t a ht htn ha
    obtain ⟨c, hc, hci, hcl, hca, _⟩ := K.get_spare hil i l a a
    have hcvia := K.via_source hil hc hci hcl
    have hca' : K.Allowed c a := ⟨hca, hc.le.trans ha.1.2⟩
    exact (edge 1 t c a (by omega) ht htn hcvia ha hca').symm.trans (hone c hcvia hc)
  have hall : ∀ t a, 0 < t → t < n → K.Via i l a → value t a = value 1 b := by
    intro t a ht htn ha
    rcases eq_or_lt_of_le (show 1 ≤ t by omega) with rfl | ht'
    · by_cases hsame : K.block a = K.block i
      · exact hone a ha hsame
      · obtain ⟨c, hc, hci, hcl, hca, _⟩ := K.get_spare ha.2 i l a a
        have hcvia := K.via_same ha hc hci hcl
        have hac : K.Allowed a c := ⟨Ne.symm hca, hc.ge⟩
        exact (edge 1 2 a c (by omega) (by omega) (by omega) ha hcvia hac).trans
          (hlater 2 c (by omega) (by omega) hcvia)
    · exact hlater t a ht' htn ha
  exact (hall p j hp hpn hj).trans (hall q k hq hqn hk).symm

end Geometry

private theorem exists_outside_four {T : Type*} [Fintype T]
    (emb : T ↪ I) (ht : 4 < Fintype.card T) (a b c d : I) :
    ∃ x, emb x ≠ a ∧ emb x ≠ b ∧ emb x ≠ c ∧ emb x ≠ d := by
  classical
  let banned : Finset I := {a, b, c, d}
  have hsize : banned.card ≤ 4 := by
    have h₀ := Finset.card_insert_le a ({b, c, d} : Finset I)
    have h₁ := Finset.card_insert_le b ({c, d} : Finset I)
    have h₂ := Finset.card_insert_le c ({d} : Finset I)
    rw [Finset.card_singleton] at h₂
    change (insert a ({b, c, d} : Finset I)).card ≤ 4
    omega
  have hn : ∃ x, emb x ∉ banned := by
    by_contra! hc
    have hi := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset T)) (t := banned)
      emb (fun x _ => hc x) emb.injective.injOn
    rw [Finset.card_univ] at hi
    omega
  obtain ⟨x, hx⟩ := hn
  have hx' : ¬(emb x = a ∨ emb x = b ∨ emb x = c ∨ emb x = d) := by simpa [banned] using hx
  exact ⟨x, fun h => hx' (.inl h), fun h => hx' (.inr (.inl h)),
    fun h => hx' (.inr (.inr (.inl h))), fun h => hx' (.inr (.inr (.inr h)))⟩

/-- The actual first, second, and singleton blocks in the manuscript. -/
abbrev Index (r : ℕ) := Fin r ⊕ (Fin 6 ⊕ Unit)

def blockRank {r : ℕ} : Index r → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def manuscriptGeometry (r : ℕ) (hr : 4 < r) : Geometry (Index r) where
  block := blockRank
  spare := by
    intro i l hne hle a b c d
    rcases i with i | (i | ⟨⟩)
    · let emb : Fin r ↪ Index r := ⟨Sum.inl, Sum.inl_injective⟩
      obtain ⟨x, hx⟩ := exists_outside_four emb (by simpa using hr) a b c d
      exact ⟨emb x, rfl, hx⟩
    · let emb : Fin 6 ↪ Index r :=
        ⟨fun x => .inr (.inl x), Sum.inr_injective.comp Sum.inl_injective⟩
      obtain ⟨x, hx⟩ := exists_outside_four emb (by simp) a b c d
      exact ⟨emb x, rfl, hx⟩
    · rcases l with l | (l | ⟨⟩)
      · simp [blockRank] at hle
      · simp [blockRank] at hle
      · exact (hne rfl).elim

abbrev actualGeometry : Geometry (Index (10 ^ 12)) :=
  manuscriptGeometry (10 ^ 12) (by decide)

def Compatible (i j k l : I) : Prop := i ≠ l ∧ j ≠ k

variable {S : Type*}

/-- Precisely the commutation and product part of the lower-length induction
hypothesis. The product bound is on total length, whereas the compatibility
bound is separate on each input length. -/
structure LawsBelow (K : Geometry I) (T : I → I → List S → G) (n : ℕ) : Prop where
  commute : ∀ i j k l u v, K.Allowed i j → K.Allowed k l → Compatible i j k l →
    u.length < n → v.length < n → Commute (T i j u) (T k l v)
  product : ∀ i j k u v, K.Allowed i j → K.Allowed j k → i ≠ k →
    u.length + v.length < n → ⁅T i j u, T j k v⁆ = T i k (u ++ v)

def splitValue (T : I → I → List S → G) (i l : I) (u : List S) (p : ℕ) (j : I) : G :=
  ⁅T i j (u.take p), T j l (u.drop p)⁆

/-- Positive cuts of an actual word are independent of the intermediate
matrix index and the cut position, assuming the precise shorter-word laws. -/
theorem word_split_independence (K : Geometry I) (T : I → I → List S → G)
    (u : List S) (hu : 3 ≤ u.length) (H : LawsBelow K T u.length)
    {i j k l : I} (hil : K.Allowed i l) {p q : ℕ}
    (hp : 0 < p) (hpn : p < u.length) (hq : 0 < q) (hqn : q < u.length)
    (hj : K.Via i l j) (hk : K.Via i l k) :
    splitValue T i l u p j = splitValue T i l u q k := by
  refine K.positive_split_independent hil u.length hu (splitValue T i l u) ?_
    hp hpn hq hqn hj hk
  intro p q j k hp hpq hqu hj hk hjk
  let a := u.take p
  let b := (u.drop p).take (q - p)
  let c := u.drop q
  have ha : a.length = p := by simp [a, Nat.min_eq_left (by omega : p ≤ u.length)]
  have hb : b.length = q - p := by
    simp only [b, List.length_take, List.length_drop]
    omega
  have hc : c.length = u.length - q := by simp [c]
  have hab : a ++ b = u.take q := by
    dsimp [a, b]
    rw [← List.take_add, Nat.add_sub_of_le (by omega : p ≤ q)]
  have hbc : b ++ c = u.drop p := by
    dsimp [b, c]
    rw [← show (u.drop p).drop (q - p) = u.drop q by
      rw [List.drop_drop, Nat.add_sub_of_le (by omega : p ≤ q)], List.take_append_drop]
  have he := H.product i j k a b hj.1 hjk hk.1.1 (by omega)
  have hf := H.product j k l b c hjk hk.2 hj.2.1 (by omega)
  have hac : Commute (T i j a) (T k l c) :=
    H.commute i j k l a c hj.1 hk.2 ⟨hil.1, hjk.1⟩ (by omega) (by omega)
  have hef : Commute ⁅T i j a, T j k b⁆ ⁅T j k b, T k l c⁆ := by
    rw [he, hf]
    exact H.commute i k j l (a ++ b) (b ++ c) hk.1 hj.2
      ⟨hil.1, Ne.symm hjk.1⟩ (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have hfc : Commute ⁅T j k b, T k l c⁆ (T k l c) := by
    rw [hf]
    exact H.commute j l k l (b ++ c) c hj.2 hk.2 ⟨hj.2.1, Ne.symm hk.2.1⟩
      (by simp only [List.length_append]; omega) (by omega)
  have hm := path_commutator (T i j a) (T j k b) (T k l c) hac hef hfc
  rw [he, hf, hab, hbc] at hm
  exact hm.symm

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendSplits
