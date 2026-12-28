import NativeRevisionGroupSplit
import Mathlib.Computability.Primrec.List

/-! Computable ordinary solution group on the exact final row list.
Marker 0 is separate from every spelled variable, whose natural index is
one plus its injective encoding. This is used only for diagonal growth,
so computability rather than a polynomial bound is the appropriate goal.
The relators are the signed row product, all three pairwise commutators,
three involution equations, and three commutators with J, together with J². -/
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace HaltingLCS.NativeRevisionGroupFinalWire
open Primrec NativeRevisionGroupSplit
/-- Definitionally the two serialized aliases of NativeRowSyntax, kept
here without its heavyweight executable compiler import. -/
abbrev NameWord := ℕ × List ℕ × ℕ
abbrev FinalWord := NameWord × NameWord × NameWord × Bool
abbrev Wire := ℕ × List (Word ℕ) × Word ℕ


def nameOrdinal (v : NameWord) : ℕ := Encodable.encode v + 1

theorem nameOrdinal_rec : Primrec nameOrdinal := Primrec.succ.comp Primrec.encode

def square (a : ℕ) : Word ℕ := [(a,false),(a,false)]
def commutator (a b : ℕ) : Word ℕ := [(a,false),(b,false),(a,true),(b,true)]

def rowProduct (r : FinalWord) : Word ℕ :=
  (nameOrdinal r.1,false) :: (nameOrdinal r.2.1,false) :: (nameOrdinal r.2.2.1,false) ::
    (bif r.2.2.2 then [(0,false)] else [])

def rowRelators (r : FinalWord) : List (Word ℕ) :=
  let a := nameOrdinal r.1
  let b := nameOrdinal r.2.1
  let c := nameOrdinal r.2.2.1
  [rowProduct r,commutator a b,commutator a c,commutator b c,
    square a,square b,square c,commutator 0 a,commutator 0 b,commutator 0 c]

theorem square_rec : Primrec square :=
  list_cons.comp (Primrec.id.pair (const false))
    (list_cons.comp (Primrec.id.pair (const false)) (const []))

theorem commutator_rec : Primrec₂ commutator :=
  (list_cons.comp (fst.pair (const false)) (list_cons.comp (snd.pair (const false))
    (list_cons.comp (fst.pair (const true)) (list_cons.comp (snd.pair (const true))
      (const []))))).to₂

theorem rowProduct_rec : Primrec rowProduct := by
  have a : Primrec fun r : FinalWord => nameOrdinal r.1 := nameOrdinal_rec.comp fst
  have b : Primrec fun r : FinalWord => nameOrdinal r.2.1 := nameOrdinal_rec.comp (fst.comp snd)
  have c : Primrec fun r : FinalWord => nameOrdinal r.2.2.1 := nameOrdinal_rec.comp (fst.comp (snd.comp snd))
  have rhs : Primrec fun r : FinalWord => r.2.2.2 := snd.comp (snd.comp snd)
  have h := Primrec.cond rhs (const [(0,false)]) (const [])
  exact list_cons.comp (a.pair (const false))
    (list_cons.comp (b.pair (const false)) (list_cons.comp (c.pair (const false)) h))

theorem rowRelators_rec : Primrec rowRelators := by
  have a : Primrec fun r : FinalWord => nameOrdinal r.1 := nameOrdinal_rec.comp fst
  have b : Primrec fun r : FinalWord => nameOrdinal r.2.1 := nameOrdinal_rec.comp (fst.comp snd)
  have c : Primrec fun r : FinalWord => nameOrdinal r.2.2.1 := nameOrdinal_rec.comp (fst.comp (snd.comp snd))
  exact list_cons.comp rowProduct_rec
    (list_cons.comp (commutator_rec.comp a b)
    (list_cons.comp (commutator_rec.comp a c)
    (list_cons.comp (commutator_rec.comp b c)
    (list_cons.comp (square_rec.comp a)
    (list_cons.comp (square_rec.comp b)
    (list_cons.comp (square_rec.comp c)
    (list_cons.comp (commutator_rec.comp (const 0) a)
    (list_cons.comp (commutator_rec.comp (const 0) b)
    (list_cons.comp (commutator_rec.comp (const 0) c) (const []))))))))))

def relatorsOf (L : List FinalWord) : List (Word ℕ) := square 0 :: L.flatMap rowRelators

theorem relatorsOf_rec : Primrec relatorsOf :=
  list_cons.comp (const (square 0)) (list_flatMap Primrec.id ((rowRelators_rec.comp snd).to₂))

def names (R : List (Word ℕ)) : List ℕ := R.flatMap (List.map Prod.fst)
theorem names_rec : Primrec names :=
  list_flatMap Primrec.id ((list_map snd ((fst.comp snd).to₂)).to₂)

def maxNames (L : List ℕ) : ℕ := L.foldr max 0
theorem maxNames_rec : Primrec maxNames :=
  list_foldr Primrec.id (const 0) ((nat_max.comp (fst.comp snd) (snd.comp snd)).to₂)

theorem maxNames_ge {L : List ℕ} {a : ℕ} (h : a ∈ L) : a ≤ maxNames L := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def wire (L : List FinalWord) : Wire :=
  (maxNames (names (relatorsOf L))+1,relatorsOf L,[(0,false)])

theorem wire_rec : Primrec wire :=
  (Primrec.succ.comp (maxNames_rec.comp (names_rec.comp relatorsOf_rec))).pair
    (relatorsOf_rec.pair (const _))

theorem wire_valid (L : List FinalWord) :
    (∀ r ∈ (wire L).2.1, r.length ≤ 5 ∧ ∀ a ∈ r, a.1 < (wire L).1) ∧
    (∀ a ∈ (wire L).2.2, a.1 < (wire L).1) ∧ (∃ j, (wire L).2.2 = [(j,false)]) := by
  refine ⟨?_,?_,⟨0,rfl⟩⟩
  · intro r hr
    refine ⟨?_,?_⟩
    · simp only [wire,relatorsOf,List.mem_cons,List.mem_flatMap] at hr
      rcases hr with rfl | ⟨row,_,hr⟩
      · decide
      · simp only [rowRelators,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · cases h : row.2.2.2 <;> simp [rowProduct,h]
        all_goals simp [square,commutator]
    · intro a ha
      have h : a.1 ∈ names (relatorsOf L) :=
        List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
      exact Nat.lt_succ_of_le (maxNames_ge h)
  · intro a ha
    simp only [wire,List.mem_singleton] at ha
    subst a
    exact Nat.zero_lt_succ _

variable {Q : Type} [Group Q]

theorem ev_square (u : ℕ → Q) (a : ℕ) : ev u (square a) = u a * u a := by
  simp [square,ev,letter]

theorem ev_commutator (u : ℕ → Q) (a b : ℕ) (h : Commute (u a) (u b)) :
    ev u (commutator a b) = 1 := by
  simp only [commutator,ev,letter,Bool.false_eq_true,↓reduceIte,mul_one]
  calc
    _ = u a * u b * (u a)⁻¹ * (u b)⁻¹ := by simp [mul_assoc]
    _ = u b * u a * (u a)⁻¹ * (u b)⁻¹ := by rw [h.eq]
    _ = 1 := by group

/-- Logical extraction of every signed triple from the exact solution
group relators, without assuming the assignment is unitary. -/
theorem extract_triples (L : List FinalWord) (u : ℕ → Q)
    (h : ∀ w ∈ (wire L).2.1, ev u w = 1) (r : FinalWord) (hr : r ∈ L) :
    u (nameOrdinal r.1) * u (nameOrdinal r.2.1) * u (nameOrdinal r.2.2.1) =
      if r.2.2.2 then u 0 else 1 := by
  have hrow : rowProduct r ∈ relatorsOf L :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp [rowRelators]⟩)
  have he := h _ hrow
  cases hb : r.2.2.2
  · simpa [rowProduct,ev,letter,hb,mul_assoc] using he
  · have hm : u 0 * u 0 = 1 := by
      have hx := h _ (show square 0 ∈ relatorsOf L by simp [relatorsOf])
      simpa [ev_square] using hx
    have hp : (u (nameOrdinal r.1) * u (nameOrdinal r.2.1) *
        u (nameOrdinal r.2.2.1)) * u 0 = 1 := by
      simpa [rowProduct,ev,letter,hb,mul_assoc] using he
    simp
    have hc := congrArg (fun q : Q => q * u 0) hp
    simpa [mul_assoc,hm] using hc

/-- Exact literal equations, involutions, central mark and within-row
commutation imply every relator of the numeric solution presentation. -/
theorem satisfy_relators (L : List FinalWord) (u : ℕ → Q)
    (hJ : u 0 * u 0 = 1)
    (hS : ∀ v : NameWord, u (nameOrdinal v) * u (nameOrdinal v) = 1)
    (hC : ∀ v : NameWord, Commute (u (nameOrdinal v)) (u 0))
    (hRow : ∀ r ∈ L,
      Commute (u (nameOrdinal r.1)) (u (nameOrdinal r.2.1)) ∧
      Commute (u (nameOrdinal r.1)) (u (nameOrdinal r.2.2.1)) ∧
      Commute (u (nameOrdinal r.2.1)) (u (nameOrdinal r.2.2.1)))
    (hP : ∀ r ∈ L, u (nameOrdinal r.1) * u (nameOrdinal r.2.1) *
      u (nameOrdinal r.2.2.1) = if r.2.2.2 then u 0 else 1) :
    ∀ w ∈ (wire L).2.1, ev u w = 1 := by
  intro w hw
  simp only [wire,relatorsOf,List.mem_cons,List.mem_flatMap] at hw
  rcases hw with rfl | ⟨r,hr,hw⟩
  · rwa [ev_square]
  · obtain ⟨h01,h02,h12⟩ := hRow r hr
    have hp := hP r hr
    simp only [rowRelators,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hb : r.2.2.2
      · simpa [rowProduct,ev,letter,hb,mul_assoc] using hp
      · simp only [hb,ite_true] at hp
        have hprod : ev u (rowProduct r) =
            (u (nameOrdinal r.1) * u (nameOrdinal r.2.1) * u (nameOrdinal r.2.2.1)) * u 0 := by
          simp [rowProduct,ev,letter,hb,mul_assoc]
        rw [hprod,hp,hJ]
    · exact ev_commutator _ _ _ h01
    · exact ev_commutator _ _ _ h02
    · exact ev_commutator _ _ _ h12
    · rw [ev_square]; exact hS _
    · rw [ev_square]; exact hS _
    · rw [ev_square]; exact hS _
    · exact ev_commutator _ _ _ (hC _).symm
    · exact ev_commutator _ _ _ (hC _).symm
    · exact ev_commutator _ _ _ (hC _).symm

#print axioms wire_rec
#print axioms wire_valid
#print axioms extract_triples
#print axioms satisfy_relators
end HaltingLCS.NativeRevisionGroupFinalWire
