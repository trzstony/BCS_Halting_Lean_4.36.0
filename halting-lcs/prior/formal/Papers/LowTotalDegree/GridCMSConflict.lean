module

public import Papers.LowTotalDegree.GridRSRestriction
import Mathlib.Tactic

/-! CMS hyperplane robustness: the actual inconsistency graph and its
degree lower bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [Fintype D] [Fintype F] [DecidableEq D]

/-- A hyperplane fixes a coordinate to a single value. -/
abbrev GridPlane (D F : Type) := D × F

/-- Local tensor legality at each permitted axis in the plane. -/
def planeLegal (C : Set (F → S)) (g : GridPlane D F → (D → F) → S) : Prop :=
  ∀ h i (x : D → F), i ≠ h.1 → x h.1 = h.2 → (fun a => g h (update x i a)) ∈ C

/-- An edge is witnessed by a disagreement on the intersection. -/
def planeConflict (g : GridPlane D F → (D → F) → S) (h k : GridPlane D F) : Prop :=
  h.1 ≠ k.1 ∧ ∃ x, x h.1 = h.2 ∧ x k.1 = k.2 ∧ g h x ≠ g k x

omit [Fintype D] [Fintype F] [DecidableEq D] in
theorem planeConflict_symm (g : GridPlane D F → (D → F) → S) (h k : GridPlane D F) :
    planeConflict g h k ↔ planeConflict g k h := by
  suffices hf : ∀ h k, planeConflict g h k → planeConflict g k h from ⟨hf h k, hf k h⟩
  rintro h k ⟨hne, x, hh, hk, hx⟩
  exact ⟨Ne.symm hne, x, hk, hh, Ne.symm hx⟩

open scoped Classical in
noncomputable def planeDegree (g : GridPlane D F → (D → F) → S) (h : GridPlane D F) : ℕ :=
  (univ.filter (planeConflict g h)).card

set_option maxHeartbeats 450000 in
-- Every unfixed coordinate supplies d distinct third planes adjacent to one endpoint.
open scoped Classical in
theorem planeConflict_degree_sum (C : Set (F → S)) {d : ℕ}
    (hd : ∀ f ∈ C, ∀ h ∈ C, f ≠ h →
      d ≤ (univ.filter (fun a => f a ≠ h a)).card)
    (g : GridPlane D F → (D → F) → S) (hg : planeLegal C g)
    {p q : GridPlane D F} (hpq : planeConflict g p q) :
    (Fintype.card D - 2) * d ≤ planeDegree g p + planeDegree g q := by
  obtain ⟨hdir, x, hxp, hxq, hx⟩ := hpq
  let I := (univ.erase p.1).erase q.1
  let A (i : D) := univ.filter (fun a : F => g p (update x i a) ≠ g q (update x i a))
  have hIq (i : D) (hi : i ∈ I) : i ≠ q.1 := (mem_erase.mp hi).1
  have hIp (i : D) (hi : i ∈ I) : i ≠ p.1 := (mem_erase.mp (mem_erase.mp hi).2).1
  have hcnt (i : D) (hi : i ∈ I) : d ≤ (A i).card := by
    apply hd _ (hg p i x (hIp i hi) hxp) _ (hg q i x (hIq i hi) hxq)
    intro he
    exact hx (by simpa only [Function.update_eq_self] using congrFun he (x i))
  let W := I.sigma A
  let e : Sigma (fun _ : D => F) ↪ D × F :=
    ⟨fun t => (t.1,t.2), fun ⟨i,a⟩ ⟨j,b⟩ h => by cases h; rfl⟩
  have hW : (Fintype.card D - 2) * d ≤ W.card := by
    have hI : I.card = Fintype.card D - 2 := by
      rw [show I = (univ.erase p.1).erase q.1 from rfl, card_erase_of_mem (by simp [Ne.symm hdir]),
        card_erase_of_mem (mem_univ _), card_univ]
      omega
    rw [show W.card = ∑ i ∈ I, (A i).card from card_sigma _ _, ← hI]
    calc
      _ = ∑ _i ∈ I, d := by simp
      _ ≤ _ := sum_le_sum hcnt
  let Np := univ.filter (planeConflict g p)
  let Nq := univ.filter (planeConflict g q)
  have hsub : W.map e ⊆ Np ∪ Nq := by
    intro w hw
    obtain ⟨⟨i,a⟩, ht, rfl⟩ := mem_map.mp hw
    obtain ⟨hi, ha⟩ := mem_sigma.mp ht
    let z := update x i a
    have hzp : z p.1 = p.2 := (update_of_ne (Ne.symm (hIp i hi)) ..).trans hxp
    have hzq : z q.1 = q.2 := (update_of_ne (Ne.symm (hIq i hi)) ..).trans hxq
    have hza : z i = a := update_self i a x
    have hne : g p z ≠ g q z := (mem_filter.mp ha).2
    have hcase : g p z ≠ g (i,a) z ∨ g q z ≠ g (i,a) z := by
      by_contra! h
      exact hne (h.1.trans h.2.symm)
    rcases hcase with hp | hq
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_univ _, Ne.symm (hIp i hi), z, hzp, hza, hp⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_univ _, Ne.symm (hIq i hi), z, hzq, hza, hq⟩))
  exact hW.trans (by
    have h := (card_le_card hsub).trans (card_union_le Np Nq)
    simpa only [card_map, Np, Nq, planeDegree] using h)

end Papers.LowTotalDegree.Grid
