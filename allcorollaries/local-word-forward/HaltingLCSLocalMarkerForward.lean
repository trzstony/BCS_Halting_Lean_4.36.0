import HaltingLCSLocalWordForward

/-! The manuscript's separate sign-flip system, including its exact
three-row forcing gadget for the zero padding variable. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace HaltingLCS.LocalMarker

open Finset
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraCompiler BaseSlofstraForward

inductive Var
  | j | jp | t | z | u | v | w | x
  deriving DecidableEq, Fintype

def markerTriple (r : Fin 4) : Triple Var :=
  ![⟨.j, .jp, .z, by decide, by decide, by decide⟩,
    ⟨.z, .u, .v, by decide, by decide, by decide⟩,
    ⟨.u, .w, .x, by decide, by decide, by decide⟩,
    ⟨.v, .w, .x, by decide, by decide, by decide⟩] r

def markerRows : Layout (Fin 4) Var where
  support r := (markerTriple r).support
  rhs r := decide (r = 0)
  nonempty r := (markerTriple r).support_nonempty

def markerConjugacy (_ : Unit) : Conjugacy Var := ⟨.t, .j, .jp⟩

def layout : Layout (FinalRow (Fin 4) Var Unit) (FinalVar Var Unit) :=
  compile markerRows markerConjugacy

def publicJ : FinalVar Var Unit := .old (.old .j)

def localT : FinalVar Var Unit := .old (.old .t)

variable {J K R : Type} [DecidableEq J] [DecidableEq K] [Ring R] [StarRing R]
  {rels : K → List J} {j : J}
variable (A : Solution (HaltingLinearCompiler.rowLayout rels j) R)

def markerVal : Var → R
  | .j => A.val (.x j)
  | .jp => A.val .jprime
  | .t => A.val .t
  | _ => 1

theorem marker_reflects (v : Var) : IsReflection (markerVal A v) := by
  cases v <;> first | exact A.reflects _ | exact reflect_one

theorem old_marker_product : A.val (.x j) * A.val .jprime = -1 := by
  let l : List (HaltingLinearCompiler.Var J K rels) := [.x j, .jprime]
  have h := A.rowProduct (.inr ())
  change l.toFinset.noncommProd A.val _ = -1 at h
  rw [Finset.noncommProd_toFinset l _ _ (by simp [l])] at h
  simpa [l] using h

theorem marker_product (r : Fin 4) :
    let T := markerTriple r
    markerVal A T.a * markerVal A T.b * markerVal A T.c = signedOne R (markerRows.rhs r) := by
  fin_cases r
  · simpa [markerTriple, markerVal, markerRows, signedOne] using old_marker_product A
  · simp [markerTriple, markerVal, markerRows, signedOne]
  · simp [markerTriple, markerVal, markerRows, signedOne]
  · simp [markerTriple, markerVal, markerRows, signedOne]

private theorem commute_in_triple (r : Fin 4) {a b : Var}
    (ha : a ∈ markerRows.support r) (hb : b ∈ markerRows.support r) :
    Commute (markerVal A a) (markerVal A b) := by
  let T := markerTriple r
  have ha' : a = T.a ∨ a = T.b ∨ a = T.c := by
    simpa [markerRows, Triple.support, T] using ha
  have hb' : b = T.a ∨ b = T.b ∨ b = T.c := by
    simpa [markerRows, Triple.support, T] using hb
  have hab : Commute (markerVal A T.a) (markerVal A T.b) := by
    fin_cases r
    · exact A.rowCommute (.inr ()) (.x j) (by simp [HaltingLinearCompiler.rowLayout])
        .jprime (by simp [HaltingLinearCompiler.rowLayout])
    · exact Commute.refl _
    · exact Commute.refl _
    · exact Commute.refl _
  have hac : Commute (markerVal A T.a) (markerVal A T.c) := by
    fin_cases r
    · exact Commute.one_right _
    · exact Commute.refl _
    · exact Commute.refl _
    · exact Commute.refl _
  have hbc : Commute (markerVal A T.b) (markerVal A T.c) := by
    fin_cases r
    · exact Commute.one_right _
    · exact Commute.refl _
    · exact Commute.refl _
    · exact Commute.refl _
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  exacts [Commute.refl _, hab, hac, hab.symm, Commute.refl _, hbc, hac.symm, hbc.symm, Commute.refl _]

def markerSolution : Solution markerRows R where
  val := markerVal A
  reflects := marker_reflects A
  rowCommute r _ hu _ hv := commute_in_triple A r hu hv
  rowProduct r := by
    let T := markerTriple r
    let l := [T.a, T.b, T.c]
    change l.toFinset.noncommProd (markerVal A) _ = _
    rw [Finset.noncommProd_toFinset l _ _ (by simp [l, T.ab, T.ac, T.bc])]
    simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] using marker_product A r

theorem marker_conditions (H : ∀ c, (HaltingLinearCompiler.conjugacy rels j c).Holds A.val)
    (u : Unit) : (markerConjugacy u).Holds (markerSolution A).val :=
  H (.inr (.inr (.inr ())))

end HaltingLCS.LocalMarker
