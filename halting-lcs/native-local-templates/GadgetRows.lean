import WordTemplate
import HaltingLCSLocalWeightedLaw
import Mathlib.Data.List.Nodup

/-! Canonical executable occurrence lists for the two-stage local layouts.
The payload of a row is taken directly from the checked structural triple;
the occurrence enumeration does not deduplicate row payloads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraCompiler
open HaltingLCS.LocalWord

structure Enumeration (A : Type) where
  list : List A
  nodup : list.Nodup
  covers : ∀ x : A, x ∈ list

namespace Enumeration

variable {A B : Type}

def equiv [DecidableEq A] (e : Enumeration A) : Fin e.list.length ≃ A :=
  (List.Nodup.getEquiv e.list e.nodup).trans
    (Equiv.subtypeUnivEquiv (fun x => e.covers x))

def map (e : Enumeration A) (f : A ≃ B) : Enumeration B where
  list := e.list.map f
  nodup := e.nodup.map f.injective
  covers b := List.mem_map.mpr ⟨f.symm b, e.covers _, f.apply_symm_apply b⟩

def sum (a : Enumeration A) (b : Enumeration B) : Enumeration (A ⊕ B) where
  list := a.list.map Sum.inl ++ b.list.map Sum.inr
  nodup := by
    rw [List.nodup_append]
    exact ⟨a.nodup.map Sum.inl_injective, b.nodup.map Sum.inr_injective, by simp⟩
  covers x := by cases x <;> simp [a.covers, b.covers]

def prod (a : Enumeration A) (b : Enumeration B) : Enumeration (A × B) where
  list := a.list.product b.list
  nodup := a.nodup.product b.nodup
  covers x := List.mem_product.mpr ⟨a.covers x.1, b.covers x.2⟩

def fin (n : ℕ) : Enumeration (Fin n) where
  list := List.finRange n
  nodup := List.nodup_finRange n
  covers := List.mem_finRange

def bool : Enumeration Bool := ⟨[false,true], by decide, by decide⟩
def unit : Enumeration Unit := ⟨[()], by decide, by decide⟩

def ofWord {I : Type} [DecidableEq I] (w : List I) : Enumeration (Names w) :=
  (fin (alphabet w).length).map (numberEquiv w)

theorem length_eq_card [DecidableEq A] [Fintype A] (e : Enumeration A) :
    e.list.length = Fintype.card A := by
  simpa using Fintype.card_congr e.equiv

end Enumeration

variable {A X V C : Type}

abbrev Packet (V : Type) := V × V × V × Bool

def packet (t : Triple V) (b : Bool) : Packet V := (t.a,t.b,t.c,b)

def packetMap (f : A → V) (p : Packet A) : Packet V :=
  (f p.1, f p.2.1, f p.2.2.1, p.2.2.2)

def packetVars [DecidableEq V] (p : Packet V) : Finset V :=
  [p.1,p.2.1,p.2.2.1].toFinset

theorem packetMap_vars [DecidableEq A] [DecidableEq V] (f : A ↪ V) (p : Packet A) :
    packetVars (packetMap f p) = (packetVars p).map f := by
  ext x
  simp only [packetVars, packetMap, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_map]
  constructor
  · rintro (h|h|h)
    · exact ⟨p.1, Or.inl rfl, h.symm⟩
    · exact ⟨p.2.1, Or.inr (Or.inl rfl), h.symm⟩
    · exact ⟨p.2.2.1, Or.inr (Or.inr rfl), h.symm⟩
  · rintro ⟨y, (rfl|rfl|rfl), rfl⟩ <;> simp

def wordCoreTriple (n : ℕ) (ik : A × A) : Triple (LocalWord.Var A n) :=
  ⟨.x ik.1, .y ik.2, .b ik.1 ik.2, by simp, by simp, by simp⟩

def compilePacket (p : X → Packet V) (c : C → Conjugacy V) :
    FinalRow X V C → Packet (FinalVar V C)
  | .inl (.inl x) => packetMap (fun v => .old (.old v)) (p x)
  | .inl (.inr y) => packetMap SixVar.old (packet (niceExtra c y) false)
  | .inr k => packet (sixExtra (niceConjugacy c) k) false

theorem compilePacket_support [DecidableEq V] [DecidableEq C] (D : Layout X V)
    (p : X → Packet V) (hp : ∀ x, packetVars (p x) = D.support x)
    (c : C → Conjugacy V) (x : FinalRow X V C) :
    packetVars (compilePacket p c x) = (compile D c).support x := by
  rcases x with (x|x)|x
  · change packetVars (packetMap (niceOld.trans sixOld) (p x)) =
      ((D.support x).map niceOld).map sixOld
    rw [packetMap_vars, hp, Finset.map_map]
  · change packetVars (packetMap sixOld (packet (niceExtra c x) false)) = _
    exact packetMap_vars sixOld _
  · rfl

theorem compilePacket_rhs [DecidableEq V] [DecidableEq C] (D : Layout X V)
    (p : X → Packet V) (hp : ∀ x, (p x).2.2.2 = D.rhs x)
    (c : C → Conjugacy V) (x : FinalRow X V C) :
    (compilePacket p c x).2.2.2 = (compile D c).rhs x := by
  rcases x with (x|x)|x
  · exact hp x
  · rfl
  · rfl

local instance conjDecEq [DecidableEq A] (n : ℕ) : DecidableEq (ConjIdx A n) :=
  inferInstanceAs (DecidableEq (A ⊕ ((A × Bool) ⊕ (Bool × Fin n))))

def wordPacket (w : List A) : LRow A w.length → Packet (LVar A w.length) :=
  compilePacket (fun x => packet (wordCoreTriple w.length x) false) (conditions w)

theorem wordPacket_support [DecidableEq A] (w : List A) (x : LRow A w.length) :
    packetVars (wordPacket w x) = (LocalWord.layout w).support x :=
  compilePacket_support (coreRows w) (fun y => packet (wordCoreTriple w.length y) false)
    (fun y => by rcases y with ⟨i,j⟩; ext z; simp [packetVars, packet, wordCoreTriple, coreRows])
    (conditions w) x

theorem wordPacket_rhs [DecidableEq A] (w : List A) (x : LRow A w.length) :
    (wordPacket w x).2.2.2 = (LocalWord.layout w).rhs x :=
  compilePacket_rhs (coreRows w) _ (fun _ => rfl) (conditions w) x

def markerPacket : LocalWeighted.MarkerRow → Packet LocalWeighted.MarkerVar :=
  compilePacket (fun i => packet (LocalMarker.markerTriple i) (decide (i = 0))) LocalMarker.markerConjugacy

theorem markerPacket_support (x : LocalWeighted.MarkerRow) :
    packetVars (markerPacket x) = LocalMarker.layout.support x :=
  compilePacket_support LocalMarker.markerRows _ (fun _ => rfl) LocalMarker.markerConjugacy x

theorem markerPacket_rhs (x : LocalWeighted.MarkerRow) :
    (markerPacket x).2.2.2 = LocalMarker.layout.rhs x :=
  compilePacket_rhs LocalMarker.markerRows _ (fun _ => rfl) LocalMarker.markerConjugacy x

def finalRows (xs : Enumeration X) (vs : Enumeration V) (cs : Enumeration C) :
    Enumeration (FinalRow X V C) :=
  (xs.sum (vs.sum (vs.sum cs))).sum ((vs.sum cs).prod (Enumeration.fin 6))

def markerVars : Enumeration LocalMarker.Var :=
  ⟨[.j,.jp,.t,.z,.u,.v,.w,.x], by decide, by decide⟩

def markerRows : Enumeration LocalWeighted.MarkerRow :=
  finalRows (Enumeration.fin 4) markerVars Enumeration.unit

theorem markerRows_count : markerRows.list.length = 75 := by decide

end HaltingLCS.NativeLocalTemplates
