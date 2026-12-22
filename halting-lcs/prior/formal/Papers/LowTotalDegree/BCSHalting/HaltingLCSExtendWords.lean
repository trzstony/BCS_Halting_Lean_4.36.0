module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendStage
import Mathlib.Tactic

/-! Exact elementary roots on all monomials from the unit, single-letter and
two-letter data of Halting-LCS.tex §5, in the abstract target group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendWords

open HaltingLCSExtendSplits HaltingLCSExtendStage
open scoped commutatorElement

variable {G I E S : Type*} [Group G]

/-- The atom at none is the distinguished unit, while atom at some s is
the selected basis letter. The product data are their given bilinear
products in the second coefficient space. The fields commute, square,
and product follow directly from the input relators on E and D. -/
structure Base (K : Geometry I) (E S G : Type*) [Group G] where
  X : I → I → E → G
  atom : Option S → E
  beta : Option S → Option S → E
  unit_left : ∀ a, beta none a = atom a
  unit_right : ∀ a, beta a none = atom a
  commute : ∀ i j k l e f, K.Allowed i j → K.Allowed k l → Compatible i j k l →
    Commute (X i j e) (X k l f)
  square : ∀ i j e, K.Allowed i j → X i j e * X i j e = 1
  product : ∀ i j k a b, K.Allowed i j → K.Allowed j k → i ≠ k →
    ⁅X i j (atom a), X j k (atom b)⁆ = X i k (beta a b)

variable {K : Geometry I} (D : Base K E S G)

theorem exists_mid {i l : I} (h : K.Allowed i l) : ∃ j, K.Via i l j := by
  obtain ⟨x, hx, hxi, hxl, _, _⟩ := K.get_spare h i l i l
  exact ⟨x, K.via_source h hx hxi hxl⟩

def mid {i l : I} (h : K.Allowed i l) : I := (exists_mid h).choose

theorem mid_via {i l : I} (h : K.Allowed i l) : K.Via i l (mid h) :=
  (exists_mid h).choose_spec

namespace Base
open Classical in
/-- Canonical construction using the cut after the first letter. Entries at
pairs that are not allowed are irrelevant. -/
def entry : (I → I → List S → G)
  | i, j, [] => D.X i j (D.atom none)
  | i, j, [a] => D.X i j (D.atom (some a))
  | i, j, [a, b] => D.X i j (D.beta (some a) (some b))
  | i, j, a :: b :: c :: tail =>
    if h : K.Allowed i j then
      ⁅D.X i (mid h) (D.atom (some a)), entry (mid h) j (b :: c :: tail)⁆
    else 1

@[simp] theorem entry_empty (i j : I) : D.entry i j [] = D.X i j (D.atom none) := rfl
@[simp] theorem entry_letter (i j : I) (a : S) :
    D.entry i j [a] = D.X i j (D.atom (some a)) := rfl
@[simp] theorem entry_two (i j : I) (a b : S) :
    D.entry i j [a, b] = D.X i j (D.beta (some a) (some b)) := rfl

theorem entry_canonical_split {i l : I} (hil : K.Allowed i l)
    (w : List S) (hw : 3 ≤ w.length) :
    D.entry i l w = splitValue D.entry i l w 1 (mid hil) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩ <;> simp at hw
  simp [entry, splitValue, hil]

private theorem initial_atom (i j : I) (w : List S) (hw : w.length < 2) :
    ∃ a, D.entry i j w = D.X i j (D.atom a) := by
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some a, rfl⟩
  · simp at hw

private theorem base_laws : LawsBelow K D.entry 2 := by
  constructor
  · intro i j k l u v hij hkl hc hu hv
    obtain ⟨a, ha⟩ := D.initial_atom i j u hu
    obtain ⟨b, hb⟩ := D.initial_atom k l v hv
    rw [ha, hb]
    exact D.commute i j k l _ _ hij hkl hc
  · intro i j k u v hij hjk hik hs
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
      · simpa [D.unit_left] using D.product i j k none none hij hjk hik
      · simpa [D.unit_left] using D.product i j k none (some b) hij hjk hik
      · simp at hs
    · rcases v with _ | ⟨b, v⟩
      · simpa [D.unit_right] using D.product i j k (some a) none hij hjk hik
      · simp at hs
    · simp at hs; omega

private theorem positive_at {n : ℕ} (hn : 2 ≤ n)
    (H : LawsBelow K D.entry n) : Positive K D.entry n := by
  intro i j l u v hij hjl hil hu hv hlen
  by_cases htwo : n = 2
  · rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hu
    · rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
      · simp at hv
      · exact D.product i j l (some a) (some b) hij hjl hil
      · simp at hlen; omega
    · simp at hlen; omega
  · have hw : (u ++ v).length = n := by simpa using hlen
    have h₃ : 3 ≤ (u ++ v).length := by omega
    have hk := K.allowed_trans hij hjl hil
    have H' : LawsBelow K D.entry (u ++ v).length := hw ▸ H
    have hi := word_split_independence K D.entry (u ++ v) h₃ H' hk
      (p := u.length) (q := 1) hu (by simp; omega) (by omega) (by omega)
      ⟨hij, hjl⟩ (mid_via hk)
    rw [← D.entry_canonical_split hk (u ++ v) h₃] at hi
    simpa [splitValue] using hi

theorem laws_below (n : ℕ) (hn : 2 ≤ n) : LawsBelow K D.entry n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : 2 ≤ n
    · exact promote K D.entry n hh (ih hh) (D.positive_at hh (ih hh))
    · have hs : n + 1 = 2 := by omega
      rw [hs]
      exact D.base_laws

theorem entry_commute {i j k l : I} (hij : K.Allowed i j) (hkl : K.Allowed k l)
    (hc : Compatible i j k l) (u v : List S) :
    Commute (D.entry i j u) (D.entry k l v) := by
  exact (D.laws_below (u.length + v.length + 2) (by omega)).commute
    i j k l u v hij hkl hc (by omega) (by omega)

theorem entry_product {i j k : I} (hij : K.Allowed i j) (hjk : K.Allowed j k)
    (hik : i ≠ k) (u v : List S) :
    ⁅D.entry i j u, D.entry j k v⁆ = D.entry i k (u ++ v) := by
  exact (D.laws_below (u.length + v.length + 2) (by omega)).product
    i j k u v hij hjk hik (by omega)

theorem entry_square {i l : I} (hil : K.Allowed i l) (u : List S) :
    D.entry i l u * D.entry i l u = 1 := by
  rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
  · exact D.square i l _ hil
  · exact D.square i l _ hil
  let j := mid hil
  have hj : K.Via i l j := mid_via hil
  have he := D.entry_product hj.1 hj.2 hil.1 [a] (b :: u)
  have hcomm : Commute (D.entry i j [a]) (D.entry i l (a :: b :: u)) :=
    D.entry_commute hj.1 hil ⟨hil.1, Ne.symm hj.1.1⟩ _ _
  rw [← show ⁅D.entry i j [a], D.entry j l (b :: u)⁆ = D.entry i l (a :: b :: u) from he]
  exact commutator_square _ _ (D.square i j _ hj.1) (by rw [he]; exact hcomm)

/-- Equivariance of the extension does not require the chosen midpoints to
be equivariant. The checked product law transports through the *image*
midpoint instead. Taking phi to be a conjugation yields the manuscript's
permutation assertion on words. -/
theorem entry_equivariant (phi : G →* G) (sigma : I → I)
    (hsigma : ∀ i j, K.Allowed i j → K.Allowed (sigma i) (sigma j))
    (hbase : ∀ i j a, K.Allowed i j →
      phi (D.X i j (D.atom a)) = D.X (sigma i) (sigma j) (D.atom a)) :
    ∀ (u : List S) i j, K.Allowed i j →
      phi (D.entry i j u) = D.entry (sigma i) (sigma j) u := by
  intro u
  induction u with
  | nil => intro i j hij; exact hbase i j none hij
  | cons a u ih =>
    intro i j hij
    rcases u with _ | ⟨b, u⟩
    · exact hbase i j (some a) hij
    let h := mid hij
    have hh : K.Via i j h := mid_via hij
    have he : ⁅D.entry i h [a], D.entry h j (b :: u)⁆ = D.entry i j (a :: b :: u) :=
      D.entry_product hh.1 hh.2 hij.1 [a] (b :: u)
    rw [← he, map_commutatorElement, ih h j hh.2]
    have hb : phi (D.entry i h [a]) = D.entry (sigma i) (sigma h) [a] :=
      hbase i h (some a) hh.1
    rw [hb]
    exact D.entry_product (hsigma i h hh.1) (hsigma h j hh.2) (hsigma i j hij).1 [a] (b :: u)

end Base

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendWords
