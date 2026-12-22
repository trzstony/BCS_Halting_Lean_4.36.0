import ExplicitCompiler
import CompactAffineCore
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Bijections relating the actual index of a row of the executable
emitter to the incidence tuple and its two independent numeric masks. -/

namespace HaltingLCS.EmitterIndices

open ExplicitCompiler CompactAffineCore

abbrev InputIndex (base : Array BaseRow) (k : ℕ) :=
  (Fin k → Fin (3 * base.size)) × (Fin (2 ^ (2 * k)) × Fin (2 ^ k))

abbrev EmittedRow (base : Array BaseRow) (k : ℕ) :=
  {r : FinalRow // r ∈ emit base k}

def incidenceList {base : Array BaseRow} {k : ℕ} (a : Fin k → Fin (3 * base.size)) : List Nat :=
  List.ofFn fun i => (a i).val

theorem mem_incidenceList_bounds {base : Array BaseRow} {k : ℕ}
    (a : Fin k → Fin (3 * base.size)) (i : Nat) (hi : i ∈ incidenceList a) :
    i < 3 * base.size := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  exact (a j).isLt

theorem incidenceList_injective {base : Array BaseRow} {k : ℕ} :
    Function.Injective (@incidenceList base k) := by
  intro a b h
  funext i
  apply Fin.ext
  have he : (fun j => (a j).val) = (fun j => (b j).val) := List.ofFn_injective h
  exact congrFun he i

theorem incidenceList_surjective {base : Array BaseRow} {k : ℕ} {inc : List Nat}
    (hlen : inc.length = k) (hh : ∀ i ∈ inc, i < 3 * base.size) :
    ∃ a : Fin k → Fin (3 * base.size), incidenceList a = inc := by
  let a (j : Fin k) : Fin (3 * base.size) :=
    ⟨inc[j.val]'(by simp [hlen]), hh _ (List.getElem_mem _)⟩
  refine ⟨a, ?_⟩
  apply List.ext_getElem
  · simp [incidenceList, hlen]
  · intro i h₁ h₂
    simp [incidenceList, a]

def toEmittedRow (base : Array BaseRow) (k : ℕ) (a : InputIndex base k) :
    EmittedRow base k :=
  ⟨comparisonRow base (incidenceList a.1) a.2.1.val a.2.2.val,
    mem_emit_iff.mpr ⟨incidenceList a.1, a.2.1.val, a.2.2.val,
      List.length_ofFn, mem_incidenceList_bounds a.1, a.2.1.isLt, a.2.2.isLt, rfl⟩⟩

/-- Every visible computed row encodes exactly one complete sample and
every supported sample is emitted. -/
noncomputable def emittedEquiv (base : Array BaseRow) (k : ℕ)
    (hbase : ∀ j : ℕ, j < base.size → (base.getD j default).Distinct) :
    InputIndex base k ≃ EmittedRow base k := by
  classical
  refine Equiv.ofBijective (toEmittedRow base k) ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨hrow, hm, hn⟩ := comparisonRow_data_injective base hbase
      (mem_incidenceList_bounds a.1) (congrArg Subtype.val h)
    exact Prod.ext (incidenceList_injective hrow) (Prod.ext (Fin.ext hm) (Fin.ext hn))
  · rintro ⟨r, hr⟩
    obtain ⟨inc, h, s, hlen, hb, hh, hs, he⟩ := mem_emit_iff.mp hr
    obtain ⟨f, hf⟩ := incidenceList_surjective hlen hb
    refine ⟨(f, ⟨h, hh⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change comparisonRow base (incidenceList f) h s = r
    simpa only [hf] using he

/-- The literal ordered list is a uniform enumeration of the sample
space, not an enumeration with hidden multiplicities. The count proof
turns surjectivity of list lookup into bijectivity. -/
noncomputable def occurrenceEquiv (base : Array BaseRow) (k : ℕ)
    (hbase : ∀ j : ℕ, j < base.size → (base.getD j default).Distinct) :
    Fin (emit base k).length ≃ EmittedRow base k := by
  classical
  let e := emittedEquiv base k hbase
  letI : Fintype (EmittedRow base k) := Fintype.ofEquiv (InputIndex base k) e
  let lookup (i : Fin (emit base k).length) : EmittedRow base k :=
    ⟨(emit base k)[i.val]'i.isLt, List.getElem_mem _⟩
  refine Equiv.ofBijective lookup ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩)
  · rintro ⟨r, hr⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨i, hi⟩, Subtype.ext he⟩
  · rw [← Fintype.card_congr e, Fintype.card_fin, emit_length]
    simp only [InputIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [Nat.pow_mul, ← Nat.mul_pow (2 ^ 2) 2 k, ← Nat.mul_pow]
    congr 1
    omega

end HaltingLCS.EmitterIndices

#print axioms HaltingLCS.EmitterIndices.emittedEquiv
#print axioms HaltingLCS.EmitterIndices.occurrenceEquiv
