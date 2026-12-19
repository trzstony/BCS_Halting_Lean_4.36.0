module

public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
import Mathlib.Tactic

/-! Explicit orderings of supports for the executable free-word compiler.
The existing finite-set layouts and their incidence laws do not change. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseRowOrder

open Finset BaseGame BaseSlofstraCompiler HaltingLinearCompiler

variable {X Y V W C I K : Type}

/-- An ordered enumeration has exactly the original incidence set in each row. -/
structure Order [DecidableEq V] (D : Layout X V) where
  letters : X → List V
  nodup : ∀ x, (letters x).Nodup
  toFinset_eq : ∀ x, (letters x).toFinset = D.support x

variable [DecidableEq V] {D : Layout X V}

theorem Order.length (O : Order D) (x : X) : (O.letters x).length = (D.support x).card := by
  rw [← O.toFinset_eq x, List.toFinset_card_of_nodup (O.nodup x)]

/-- Classical fallback for abstract layouts not supplied with ordered words. -/
noncomputable def unordered (D : Layout X V) : Order D :=
  ⟨fun x => (D.support x).toList, fun x => (D.support x).nodup_toList,
    fun x => Finset.toList_toFinset (D.support x)⟩

/-- Extending a layout preserves the explicit order on the old rows.
New rows are written directly in the order of their triple constructors. -/
def adjoinOrder [DecidableEq W] (O : Order D) (old : V ↪ W) (extra : Y → Triple W) :
    Order (adjoin D old extra) where
  letters :=
    Sum.elim (fun x => (O.letters x).map old) (fun y => [(extra y).a, (extra y).b, (extra y).c])
  nodup := by
    rintro (x | y)
    · exact (O.nodup x).map old.injective
    · simp [Triple.ab, Triple.ac, Triple.bc]
  toFinset_eq := by
    rintro (x | y)
    · change ((O.letters x).map old).toFinset = (D.support x).map old
      ext w
      simp only [List.mem_toFinset, List.mem_map, DFunLike.coe, Finset.mem_map]
      rw [← O.toFinset_eq x]
      simp only [List.mem_toFinset]
    · simp [adjoin, Triple.support]

/-- The exact compiled row words, obtained without choosing a list
representative of a finite set. -/
def compiledOrder [DecidableEq C] (O : Order D) (c : C → Conjugacy V) : Order (compile D c) :=
  adjoinOrder (adjoinOrder O niceOld (niceExtra c)) sixOld (sixExtra (niceConjugacy c))

/-- The original row ordering for the marker compiler. -/
def linearOrder [DecidableEq I] [DecidableEq K] (rels : K → List I) (j : I) :
    Order (rowLayout rels j) where
  letters := Sum.elim (fun p => [.x p.1, .y p.2, .b p.1 p.2]) (fun _ => [.x j, .jprime])
  nodup := by rintro (p | _); all_goals simp
  toFinset_eq := by rintro (p | _); all_goals simp [rowLayout]

end Papers.LowTotalDegree.BCSHalting.BaseRowOrder
