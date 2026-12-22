module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendSplits
import Mathlib.Tactic

/-! A single promotion step for the elementary word laws of Halting-LCS.tex §5.
It takes independence of all positive splits at its new degree, and derives
the compatible commutations, involutivity, and both empty-word products. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendStage

open HaltingLCSExtendSplits
open scoped commutatorElement

variable {G I S : Type*} [Group G]
variable (K : Geometry I) (T : I → I → List S → G) (n : ℕ)

/-- Output of the positive-split step at the new length. -/
def Positive : Prop :=
  ∀ i j l u v, K.Allowed i j → K.Allowed j l → i ≠ l →
    0 < u.length → 0 < v.length → u.length + v.length = n →
    ⁅T i j u, T j l v⁆ = T i l (u ++ v)

private theorem commute_commutator_left {a b c : G}
    (ha : Commute a c) (hb : Commute b c) : Commute ⁅a, b⁆ c := by
  rw [commutatorElement_def]
  exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left

/-- Prove compatible commutation at the new stage by induction on the sum
of both word lengths; the larger of the two lengths stays bounded by n. -/
theorem stage_commute (hn : 2 ≤ n) (hprev : LawsBelow K T n) (hpos : Positive K T n) :
    ∀ i j k l u v, K.Allowed i j → K.Allowed k l → Compatible i j k l →
      u.length ≤ n → v.length ≤ n → Commute (T i j u) (T k l v) := by
  let C (N : ℕ) := ∀ i j k l (u v : List S),
    K.Allowed i j → K.Allowed k l → Compatible i j k l →
    u.length ≤ n → v.length ≤ n → u.length + v.length = N → Commute (T i j u) (T k l v)
  have allC (N : ℕ) : C N := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      have atTop : ∀ i j k l (u v : List S),
          K.Allowed i j → K.Allowed k l → Compatible i j k l →
          u.length = n → v.length ≤ n → u.length + v.length = N →
          Commute (T i j u) (T k l v) := by
        intro i j k l u v hij hkl hc hu hv hsum
        obtain ⟨x, hx, hxi, hxj, hxk, hxl⟩ := K.get_spare hij i j k l
        have hxvia := K.via_source hij hx hxi hxj
        rcases u with _ | ⟨a, u⟩
        · simp at hu; omega
        have hsz : 1 + u.length = n := by simpa [Nat.add_comm] using hu
        have hsplit := hpos i x j [a] u hxvia.1 hxvia.2 hij.1 (by simp)
          (by omega) (by simpa using hsz)
        change ⁅T i x [a], T x j u⁆ = T i j (a :: u) at hsplit
        rw [← hsplit]
        apply commute_commutator_left
        · exact ih (1 + v.length) (by omega) i x k l [a] v hxvia.1 hkl
            ⟨hc.1, hxk⟩ (by simpa using (show 1 ≤ n by omega)) hv (by simp)
        · exact ih (u.length + v.length) (by omega) x j k l u v hxvia.2 hkl
            ⟨hxl, hc.2⟩ (by omega) hv rfl
      intro i j k l u v hij hkl hc hu hv hsum
      by_cases huw : u.length = n
      · exact atTop i j k l u v hij hkl hc huw hv hsum
      by_cases hvw : v.length = n
      · exact (atTop k l i j v u hkl hij ⟨Ne.symm hc.2, Ne.symm hc.1⟩ hvw hu
          (by rw [Nat.add_comm, hsum])).symm
      · exact hprev.commute i j k l u v hij hkl hc (by omega) (by omega)
  intro i j k l u v hij hkl hc hu hv
  exact allC (u.length + v.length) i j k l u v hij hkl hc hu hv rfl

/-- Right multiplication by the empty word, represented by the element at
the unit coefficient rather than by the group identity. -/
theorem stage_unit_right (hn : 2 ≤ n) (hprev : LawsBelow K T n) (hpos : Positive K T n)
    {i j l : I} (hij : K.Allowed i j) (hjl : K.Allowed j l) (hil : i ≠ l)
    (w : List S) (hw : w.length = n) :
    ⁅T i j w, T j l []⁆ = T i l w := by
  have hfull := stage_commute K T n hn hprev hpos
  obtain ⟨x, hx, hxi, hxj, hxl, _⟩ := K.get_spare hij i j l l
  have hxvia := K.via_source hij hx hxi hxj
  have hxl' := K.allowed_trans hxvia.2 hjl hxl
  rcases w with _ | ⟨a, w⟩
  · simp at hw; omega
  have hsz : 1 + w.length = n := by simpa [Nat.add_comm] using hw
  have he := hpos i x j [a] w hxvia.1 hxvia.2 hij.1 (by simp) (by omega)
    (by simpa using hsz)
  have hf := hprev.product x j l w [] hxvia.2 hjl hxl (by simp; omega)
  rw [List.append_nil] at hf
  have hac := hfull i x j l [a] [] hxvia.1 hjl ⟨hil, hxj⟩ (by simp; omega) (by simp)
  have hef : Commute ⁅T i x [a], T x j w⁆ ⁅T x j w, T j l []⁆ := by
    rw [he, hf]
    exact hfull i j x l ([a] ++ w) w hij hxl' ⟨hil, Ne.symm hxj⟩ (by simp; omega) (by omega)
  have hfc : Commute ⁅T x j w, T j l []⁆ (T j l []) := by
    rw [hf]
    exact hfull x l j l w [] hxl' hjl ⟨hxl, Ne.symm hjl.1⟩ (by omega) (by simp)
  have h := path_commutator (T i x [a]) (T x j w) (T j l []) hac hef hfc
  rw [he, hf] at h
  exact h.trans (hpos i x l [a] w hxvia.1 hxl' hil (by simp) (by omega) (by simpa using hsz))

/-- Left multiplication by the empty word. -/
theorem stage_unit_left (hn : 2 ≤ n) (hprev : LawsBelow K T n) (hpos : Positive K T n)
    {i j l : I} (hij : K.Allowed i j) (hjl : K.Allowed j l) (hil : i ≠ l)
    (w : List S) (hw : w.length = n) :
    ⁅T i j [], T j l w⁆ = T i l w := by
  have hfull := stage_commute K T n hn hprev hpos
  obtain ⟨x, hx, hxi, hxj, hxl, _⟩ := K.get_spare hjl i j l l
  have hxvia := K.via_source hjl hx hxj hxl
  have hix := K.allowed_trans hij hxvia.1 (Ne.symm hxi)
  rcases w with _ | ⟨a, w⟩
  · simp at hw; omega
  have hsz : 1 + w.length = n := by simpa [Nat.add_comm] using hw
  have he := hprev.product i j x [] [a] hij hxvia.1 (Ne.symm hxi) (by simp; omega)
  simp only [List.nil_append] at he
  have hf := hpos j x l [a] w hxvia.1 hxvia.2 hjl.1 (by simp) (by omega)
    (by simpa using hsz)
  have hac := hfull i j x l [] w hij hxvia.2 ⟨hil, Ne.symm hxj⟩ (by simp) (by omega)
  have hef : Commute ⁅T i j [], T j x [a]⁆ ⁅T j x [a], T x l w⁆ := by
    rw [he, hf]
    exact hfull i x j l [a] ([a] ++ w) hix hjl ⟨hil, hxj⟩ (by simp; omega) (by simp; omega)
  have hfc : Commute ⁅T j x [a], T x l w⁆ (T x l w) := by
    rw [hf]
    exact hfull j l x l ([a] ++ w) w hjl hxvia.2 ⟨hjl.1, Ne.symm hxl⟩
      (by simp; omega) (by omega)
  have h := path_commutator (T i j []) (T j x [a]) (T x l w) hac hef hfc
  rw [he, hf] at h
  exact h.symm.trans (hpos i x l [a] w hix hxvia.2 hil (by simp) (by omega) (by simpa using hsz))

/-- Empty-factor products are restored, so the complete commutation and
product laws promote to the next stage. -/
theorem promote (hn : 2 ≤ n) (hprev : LawsBelow K T n) (hpos : Positive K T n) :
    LawsBelow K T (n + 1) := by
  constructor
  · intro i j k l u v hij hkl hc hu hv
    exact stage_commute K T n hn hprev hpos i j k l u v hij hkl hc (by omega) (by omega)
  · intro i j l u v hij hjl hil hs
    by_cases hlt : u.length + v.length < n
    · exact hprev.product i j l u v hij hjl hil hlt
    have heq : u.length + v.length = n := by omega
    rcases u with _ | ⟨a, u⟩
    · exact stage_unit_left K T n hn hprev hpos hij hjl hil v (by simpa using heq)
    rcases v with _ | ⟨b, v⟩
    · simpa using stage_unit_right K T n hn hprev hpos hij hjl hil (a :: u) (by simpa using heq)
    exact hpos i j l (a :: u) (b :: v) hij hjl hil (by simp) (by simp) heq

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendStage
