import NativeRevisionGroupWireValidity
import NativeRevisionGroupQuotient

namespace HaltingLCS.NativeRevisionGroupSplit

def decodeName (n j : ℕ) : New ℕ :=
  if j < n then .inl j else .inr ((j-n)/2, decide ((j-n)%2 = 1))

theorem decode_old (n j : ℕ) (h : j<n) : decodeName n (encodeName n (.inl j)) = .inl j := by
  simp [encodeName,decodeName,h]

theorem decode_fresh (n i : ℕ) (b : Bool) :
    decodeName n (encodeName n (.inr (i,b))) = .inr (i,b) := by
  cases b
  · have h : ¬ n + 2*i < n := by omega
    simp [encodeName,decodeName,h]
  · have h : ¬ n + 2*i + 1 < n := by omega
    simp [encodeName,decodeName,h]
    constructor
    · omega
    · exact decide_eq_true (by omega)

theorem eval_encode {G : Type} [Group G] (u : ℕ → G) (n : ℕ) (w : Word (New ℕ)) :
    ev u (encodeSplitWord n w) = ev (u ∘ encodeName n) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change letter u (encodeName n a.1,a.2) * ev u (encodeSplitWord n w) = _
    rw [ih]
    rfl

theorem split_old_name {i j : ℕ} {w : Word ℕ} {r : Word (New ℕ)} {b : Bool}
    (hr : r ∈ split i w) (hj : (Sum.inl j,b) ∈ r) :
    (j,b) ∈ w := by
  rcases w with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g,w⟩⟩⟩⟩⟩⟩
  all_goals simp [split,lift,z] at hr
  all_goals rcases hr with rfl | rfl | rfl <;> simp at hj ⊢
  all_goals aesop

theorem assignment_wire_iff {G : Type} [Group G] (p : Wire)
    (hR : ∀ r ∈ p.2.1, validNames p.1 r) (hm : validNames p.1 p.2.2) :
    (∃ u : ℕ → G, (∀ w ∈ p.2.1, ev u w = 1) ∧ ev u p.2.2 ≠ 1) ↔
      ∃ u : ℕ → G, (∀ w ∈ (shortenWire p).2.1, ev u w = 1) ∧
        ev u (shortenWire p).2.2 ≠ 1 := by
  constructor
  · rintro ⟨u,hu,hw⟩
    let v := extend u p.2.1
    let t := v ∘ decodeName p.1
    have hback (l : ℕ × Bool) (hl : l.1 < p.1) : letter t l = letter u l := by
      unfold letter t v
      rw [Function.comp_apply, show decodeName p.1 l.1 = Sum.inl l.1 by simp [decodeName,hl]]
      rfl
    refine ⟨t, ?_, ?_⟩
    · intro w hw
      rw [shortenWire_exact] at hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      obtain ⟨l,hl,hr'⟩ := List.mem_flatten.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      rw [eval_encode]
      have eqV : ∀ a ∈ r, letter (t ∘ encodeName p.1) a = letter v a := by
        intro a ha
        rcases a with ⟨a,b⟩
        cases a with
        | inl j =>
          have hj := hR _ (List.get_mem _ i) _ (split_old_name hr' ha)
          unfold letter t
          simp only [Function.comp_apply, decode_old _ _ hj]
        | inr a =>
          rcases a with ⟨j,c⟩
          unfold letter t
          simp only [Function.comp_apply,decode_fresh]
      have same : ∀ (w : Word (New ℕ)), (∀ a ∈ w, letter (t ∘ encodeName p.1) a = letter v a) →
          ev (t ∘ encodeName p.1) w = ev v w := by
        intro w h
        induction w with
        | nil => rfl
        | cons a w ih =>
          rw [ev,ev,h a (by simp),ih (fun a ha => h a (by simp [ha]))]
      have eqEv := same r eqV
      rw [eqEv]
      exact extend_split u p.2.1 i (hu _ (List.get_mem _ i)) _ hr'
    · change ev t p.2.2 ≠ 1
      have ee : ∀ (w : Word ℕ), validNames p.1 w → ev t w = ev u w := by
        intro w h
        induction w with
        | nil => rfl
        | cons a w ih =>
          rw [ev,ev,hback a (h a (by simp)),ih (fun l hl => h l (by simp [hl]))]
      rw [ee _ hm]
      exact hw
  · rintro ⟨u,hu,hm⟩
    refine ⟨u, ?_, hm⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    have h := split_prod (u ∘ encodeName p.1) i (p.2.1.get i)
    have he : ev ((u ∘ encodeName p.1) ∘ Sum.inl) (p.2.1.get i) = ev u (p.2.1.get i) := by
      rfl
    rw [← he,← h]
    apply List.prod_eq_one
    intro g hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    rw [← eval_encode]
    apply hu
    rw [shortenWire_exact]
    exact List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,hr⟩,rfl⟩

theorem wire_pointwise {G : Type} [Group G] (d : G → ℝ)
    (h1 : d 1 = 0) (hmul : ∀ a b, d (a*b) ≤ d a+d b)
    (p : Wire) (u : ℕ → G) (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ r ∈ (shortenWire p).2.1, d (ev u r) ≤ α) :
    ∀ r ∈ p.2.1, d (ev u r) ≤ 3*α := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  have hh := pointwise_split d h1 hmul (u ∘ encodeName p.1) i (p.2.1.get i) α hα (fun r hr => by
    rw [← eval_encode]
    apply h
    rw [shortenWire_exact]
    exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hr⟩,rfl⟩)
  exact hh

theorem wire_finiteQuotient_iff (p : Wire)
    (hR : ∀ r ∈ p.2.1, validNames p.1 r) (hm : validNames p.1 p.2.2) :
    finiteQuotient p.2.1 p.2.2 ↔ finiteQuotient (shortenWire p).2.1 (shortenWire p).2.2 := by
  constructor
  · rintro ⟨G,hG,hF,f,_,hm'⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,n⟩ := quotient_assignment _ _ f hm'
    obtain ⟨u,hu,hn⟩ := (assignment_wire_iff (G := G) p hR hm).mp ⟨_,h,n⟩
    exact assignment_quotient _ _ u hu hn
  · rintro ⟨G,hG,hF,f,_,hm'⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,n⟩ := quotient_assignment _ _ f hm'
    obtain ⟨u,hu,hn⟩ := (assignment_wire_iff (G := G) p hR hm).mpr ⟨_,h,n⟩
    exact assignment_quotient _ _ u hu hn

#print axioms wire_pointwise
#print axioms wire_finiteQuotient_iff
#print axioms assignment_wire_iff
end HaltingLCS.NativeRevisionGroupSplit
