import Mathlib.Tactic
import Mathlib.Algebra.Group.Basic

/-! Explicit length-five to length-three presentation conversion. Fresh
generators are indexed by the original row occurrence, not the word. -/
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeRevisionGroupSplit

abbrev Word (I : Type) := List (I × Bool)
abbrev New (I : Type) := I ⊕ (ℕ × Bool)

def letter {I G : Type} [Group G] (u : I → G) (l : I × Bool) : G :=
  if l.2 then (u l.1)⁻¹ else u l.1

def ev {I G : Type} [Group G] (u : I → G) : Word I → G
  | [] => 1
  | l :: w => letter u l * ev u w


def lift {I : Type} (w : Word I) : Word (New I) :=
  w.map fun l => (.inl l.1, l.2)

def z {I : Type} (i : ℕ) (b inv : Bool) : New I × Bool := (.inr (i,b),inv)

def split {I : Type} (i : ℕ) (w : Word I) : List (Word (New I)) :=
  match lift w with
  | [a,b,c,d] => [[a,b,z i false true], [z i false false,c,d]]
  | [a,b,c,d,e] => [[a,b,z i false true], [z i false false,c,z i true true],
                     [z i true false,d,e]]
  | v => [v]

theorem ev_append {I G : Type} [Group G] (u : I → G) (a b : Word I) :
    ev u (a ++ b) = ev u a * ev u b := by
  induction a with
  | nil => simp [ev]
  | cons x a ih => simp [ev, ih, mul_assoc]

theorem ev_lift {I G : Type} [Group G] (u : New I → G) (w : Word I) :
    ev u (lift w) = ev (u ∘ Sum.inl) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change letter u (Sum.inl l.1,l.2) * ev u (lift w) = letter (u ∘ Sum.inl) l * ev (u ∘ Sum.inl) w
    rw [ih]
    rfl

theorem split_prod {I G : Type} [Group G] (u : New I → G) (i : ℕ) (w : Word I) :
    ((split i w).map (ev u)).prod = ev (u ∘ Sum.inl) w := by
  rw [← ev_lift]
  unfold split
  generalize lift w = v
  split <;> simp [ev, z, letter, mul_assoc]

theorem split_short {I : Type} (i : ℕ) (w : Word I) (h : w.length ≤ 5) :
    ∀ r ∈ split i w, r.length ≤ 3 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f,w⟩⟩⟩⟩⟩⟩
  all_goals simp [split, lift] at *
  omega

theorem split_count {I : Type} (i : ℕ) (w : Word I) :
    0 < (split i w).length ∧ (split i w).length ≤ 3 := by
  unfold split
  split <;> simp


def allRows {I : Type} (R : List (Word I)) : List (Word (New I)) :=
  (List.ofFn fun i : Fin R.length => split i (R.get i)).flatten

theorem allRows_short {I : Type} (R : List (Word I))
    (h : ∀ w ∈ R, w.length ≤ 5) :
    ∀ r ∈ allRows R, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_flatten.mp hr with ⟨l,hl,hr⟩
  rcases List.mem_ofFn.mp hl with ⟨i,rfl⟩
  exact split_short i (R.get i) (h _ (List.get_mem R i)) r hr

def extend {I G : Type} [Group G] (u : I → G) (R : List (Word I)) : New I → G
  | .inl a => u a
  | .inr (i,b) => ev u ((R[i]?.getD []).take (if b then 3 else 2))

theorem extend_split {I G : Type} [Group G] (u : I → G) (R : List (Word I))
    (i : Fin R.length) (h : ev u (R.get i) = 1) :
    ∀ r ∈ split i (R.get i), ev (extend u R) r = 1 := by
  have he : R[i.val]?.getD [] = R.get i := by simp
  generalize hw : R.get i = w at h he ⊢
  have hh : ∀ a : I × Bool, letter (extend u R) (.inl a.1,a.2) = letter u a := fun _ => rfl
  have hz : ∀ b inv, letter (extend u R) (z (I := I) i b inv) =
      (if inv then (ev u (w.take (if b then 3 else 2)))⁻¹ else ev u (w.take (if b then 3 else 2))) := by
    intro b inv
    change (if inv then (ev u ((R[i.val]?.getD []).take (if b then 3 else 2)))⁻¹ else ev u ((R[i.val]?.getD []).take (if b then 3 else 2))) = _
    rw [he]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f,w⟩⟩⟩⟩⟩⟩
  all_goals simp only [split, lift, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] 
  all_goals intro r hr
  all_goals rcases hr with rfl | rfl | rfl <;>
    simp only [ev, hh, hz, Bool.false_eq_true, decide_true, ite_false, ite_true, List.take_succ_cons, List.take_zero, mul_one] at h ⊢ <;>
    try group
  all_goals first | simpa [mul_assoc] using h | (rw [show List.map (fun l : I × Bool => (Sum.inl l.1,l.2)) w = lift w from rfl, ev_lift]; simpa [mul_assoc, Function.comp_def, extend] using h)


theorem extension_iff {I G : Type} [Group G] (R : List (Word I)) (m : Word I) :
    (∃ u : I → G, (∀ w ∈ R, ev u w = 1) ∧ ev u m ≠ 1) ↔
      ∃ u : New I → G, (∀ w ∈ allRows R, ev u w = 1) ∧ ev u (lift m) ≠ 1 := by
  constructor
  · rintro ⟨u,hu,hm⟩
    refine ⟨extend u R, ?_, ?_⟩
    · intro w hw
      rcases List.mem_flatten.mp hw with ⟨l,hl,hw⟩
      rcases List.mem_ofFn.mp hl with ⟨i,rfl⟩
      exact extend_split u R i (hu _ (List.get_mem R i)) w hw
    · rwa [ev_lift]
  · rintro ⟨u,hu,hm⟩
    refine ⟨u ∘ Sum.inl, ?_, ev_lift u m ▸ hm⟩
    intro w hw
    rcases List.mem_iff_get.mp hw with ⟨i,rfl⟩
    rw [← split_prod u i]
    apply List.prod_eq_one
    intro x hx
    rcases List.mem_map.mp hx with ⟨r,hr,rfl⟩
    apply hu
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, hr⟩

/-- The factor-nine bound for a mean of 1, 2, or 3 nonnegative defects.
This is the scalar Cauchy–Schwarz estimate used for each row's replacement. -/
theorem squared_defect_mean (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hle : d ≤ a+b+c) :
    d^2 ≤ 9 * ((a^2+b^2+c^2)/3) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c),
    mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ a+b+c+d by linarith)]

theorem prod_defect {G : Type} [Group G] (d : G → ℝ)
    (h1 : d 1 = 0) (hm : ∀ a b, d (a*b) ≤ d a+d b) (L : List G) :
    d L.prod ≤ (L.map d).sum := by
  induction L with
  | nil => simp [h1]
  | cons a L ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (hm a L.prod).trans (by linarith)

theorem pointwise_split {I G : Type} [Group G] (d : G → ℝ)
    (h1 : d 1 = 0) (hm : ∀ a b, d (a*b) ≤ d a+d b)
    (u : New I → G) (i : ℕ) (w : Word I) (α : ℝ) (hα : 0 ≤ α)
    (hr : ∀ r ∈ split i w, d (ev u r) ≤ α) :
    d (ev (u ∘ Sum.inl) w) ≤ 3*α := by
  rw [← split_prod u i w]
  apply (prod_defect d h1 hm _).trans
  have hsum : (((split i w).map (ev u)).map d).sum ≤ ((split i w).length : ℝ)*α := by
    simp only [List.map_map]
    generalize hs : split i w = L at hr ⊢
    clear hs
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hr a (by simp)
      have hh := ih (fun r hr' => hr r (by simp [hr']))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Function.comp_apply]
      linarith
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (split_count i w).2) hα)

theorem list_mean_square (L : List ℝ) (hn : 0 < L.length) (hl : L.length ≤ 3)
    (x : ℝ) (hx : 0 ≤ x) (h : x ≤ L.sum) (hL : ∀ y ∈ L, 0 ≤ y) :
    x^2 ≤ 9 * ((L.map (fun y => y^2)).sum / L.length) := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e,L⟩⟩⟩⟩
  · simp at hn
  · simp at h hL ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+x by linarith)]
  · simp at h hL ⊢
    nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+x by linarith [hL.1,hL.2])]
  · simp at h hL ⊢
    nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+c+x by linarith [hL.1,hL.2.1,hL.2.2])]
  · simp at hl; omega

theorem split_mean {I G : Type} [Group G] (d : G → ℝ)
    (h1 : d 1 = 0) (hm : ∀ a b, d (a*b) ≤ d a+d b)
    (hn : ∀ a, 0 ≤ d a) (u : New I → G) (i : ℕ) (w : Word I) :
    d (ev (u ∘ Sum.inl) w)^2 ≤
      9 * (((split i w).map (fun r => d (ev u r)^2)).sum / (split i w).length) := by
  let L := ((split i w).map (ev u)).map d
  have hL : ∀ y ∈ L, 0 ≤ y := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact hn a
  have hc : L.length = (split i w).length := by simp [L]
  have h := list_mean_square L (hc.symm ▸ (split_count i w).1) (hc.symm ▸ (split_count i w).2)
    (d (ev (u ∘ Sum.inl) w)) (hn _) (by
      rw [← split_prod u i w]
      exact prod_defect d h1 hm _) hL
  simpa [L, List.map_map, Function.comp_def] using h

#print axioms split_mean
#print axioms pointwise_split
#print axioms split_prod
#print axioms split_short
#print axioms allRows_short
#print axioms extend_split
#print axioms extension_iff
#print axioms squared_defect_mean
end HaltingLCS.NativeRevisionGroupSplit
