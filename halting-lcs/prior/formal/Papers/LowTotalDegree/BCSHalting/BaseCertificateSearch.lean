module

public import Papers.LowTotalDegree.BCSHalting.BaseCertifiedObstruction
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! A terminating exhaustive search for finite free-word certificates.
Termination is proved by normal-closure membership but the runtime uses
only natural-number decoding and decidable reduced free-word equality. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate

variable {V C K : Type} [DecidableEq V] [Encodable V] [Encodable C]

/-- A raw certificate uses signed word lists for conjugators, allowing
search by the standard natural-number code of lists and products. -/
abbrev RawCertificate (V C : Type) := List (List (V × Bool) × C × Bool)

def RawCertificate.interpret (L : RawCertificate V C) : List (Letter (FreeGroup V) C) :=
  L.map fun p => ⟨FreeGroup.mk p.1, p.2.1, p.2.2⟩

omit [DecidableEq V] [Encodable V] [Encodable C] in
theorem exists_raw_certificate (R : C → FreeGroup V) {w : FreeGroup V}
    (h : w ∈ Subgroup.normalClosure (Set.range R)) :
    ∃ L : RawCertificate V C, eval R L.interpret = w := by
  classical
  obtain ⟨L, hL⟩ := exists_certificate R h
  let Q : RawCertificate V C := L.map fun a => (a.conjugator.toWord, a.index, a.inverse)
  refine ⟨Q, ?_⟩
  have e : Q.interpret = L := by
    unfold Q RawCertificate.interpret
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    apply List.map_congr_left
    rintro ⟨a,c,b⟩ _
    simp only [Function.comp_apply, FreeGroup.mk_toWord, id_eq]
  rwa [e]

def certificateAt (R : C → FreeGroup V) (w : FreeGroup V) (n : ℕ) : Bool :=
  match Encodable.decode (α := RawCertificate V C) n with
  | some L => decide (eval R L.interpret = w)
  | none => false

theorem exists_certificateAt (R : C → FreeGroup V) {w : FreeGroup V}
    (h : w ∈ Subgroup.normalClosure (Set.range R)) : ∃ n, certificateAt R w n = true := by
  obtain ⟨L, hL⟩ := exists_raw_certificate R h
  exact ⟨Encodable.encode L, by simp [certificateAt, hL]⟩

/-- The first accepted certificate, as an actual executable list. -/
def findCertificate (R : C → FreeGroup V) (w : FreeGroup V)
    (h : w ∈ Subgroup.normalClosure (Set.range R)) : List (Letter (FreeGroup V) C) :=
  ((Encodable.decode (α := RawCertificate V C)
    (Nat.find (exists_certificateAt R h))).getD []).interpret

theorem findCertificate_spec (R : C → FreeGroup V) (w : FreeGroup V)
    (h : w ∈ Subgroup.normalClosure (Set.range R)) :
    eval R (findCertificate R w h) = w := by
  let n := Nat.find (exists_certificateAt R h)
  have he : certificateAt R w n = true := Nat.find_spec (exists_certificateAt R h)
  change eval R ((Encodable.decode (α := RawCertificate V C) n).getD []).interpret = w
  unfold certificateAt at he
  cases hd : Encodable.decode (α := RawCertificate V C) n with
  | none => simp only [hd, Bool.false_eq_true] at he
  | some L =>
    rw [hd] at he
    exact of_decide_eq_true he

def Deductions.searchCertificates {R : C → FreeGroup V} {Rold : K → FreeGroup V}
    {w a j t J : FreeGroup V} (H : Deductions R Rold w a j t J) :
    Certificates R Rold w a j t J :=
  ⟨fun k => findCertificate R _ (H.old k),
    findCertificate R _ H.marker, findCertificate R _ H.flip,
    fun k => findCertificate_spec R _ (H.old k),
    findCertificate_spec R _ H.marker, findCertificate_spec R _ H.flip⟩

end Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate
