module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearDiagonal
public import Papers.LowTotalDegree.BCSHalting.NumericWireCode
import Mathlib.Tactic

/-! Exact ordinary solution-group relators of the encoded ternary rows.
The compiler ignores masses, since the wire has already removed zero-weight
rows. Semidecision uses natural names; its marked identity is equivalent
to that in the presentation with only the finitely many used generators. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearWireGroup

open Primrec NumericWireCode NonhyperlinearDiagonal
open BaseCertificateComputability (Word)
open UniversalTM0Pipeline (Program)

abbrev Letter := Option ℕ
abbrev W := Word Letter

def J : W := [(none, true)]

def square (g : Letter) : W := [(g, true), (g, true)]

def commutator (g h : Letter) : W := [(g, true), (h, true), (g, false), (h, false)]

def rowVars (r : RowCode) : List Letter := [some r.1, some r.2.1, some r.2.2.1]

def rowProduct (r : RowCode) : W :=
  (rowVars r).map (fun x => (x, true)) ++ (if r.2.2.2.1 then J else [])

def rowCommutators (r : RowCode) : List W :=
  [commutator (some r.1) (some r.2.1), commutator (some r.1) (some r.2.2.1),
    commutator (some r.2.1) (some r.2.2.1)]

def rowRelators (r : RowCode) : List W :=
  [rowProduct r] ++ rowCommutators r ++ (rowVars r).map square ++
    (rowVars r).map (commutator none)

def words (L : List RowCode) : List W := square none :: L.flatMap rowRelators

private theorem square_rec : Primrec square :=
  list_cons.comp (Primrec.id.pair (const true))
    (list_cons.comp (Primrec.id.pair (const true)) (const []))

private theorem commutator_rec : Primrec₂ commutator :=
  (list_cons.comp (fst.pair (const true)) (list_cons.comp (snd.pair (const true))
    (list_cons.comp (fst.pair (const false)) (list_cons.comp (snd.pair (const false))
      (const []))))).to₂

private theorem v₀_rec : Primrec fun r : RowCode => some r.1 := option_some.comp fst
private theorem v₁_rec : Primrec fun r : RowCode => some r.2.1 := option_some.comp (fst.comp snd)
private theorem v₂_rec : Primrec fun r : RowCode => some r.2.2.1 :=
  option_some.comp (fst.comp (snd.comp snd))

private theorem rowVars_rec : Primrec rowVars :=
  list_cons.comp v₀_rec (list_cons.comp v₁_rec (list_cons.comp v₂_rec (const [])))

private theorem rowProduct_rec : Primrec rowProduct := by
  have hb : Primrec fun r : RowCode => r.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hc : Primrec fun r : RowCode => if r.2.2.2.1 then J else [] :=
    (Primrec.cond hb (const J) (const [])).of_eq fun r => by cases r.2.2.2.1 <;> rfl
  exact list_append.comp (list_map rowVars_rec ((snd.pair (const true)).to₂)) hc

private theorem rowCommutators_rec : Primrec rowCommutators :=
  list_cons.comp (commutator_rec.comp v₀_rec v₁_rec)
    (list_cons.comp (commutator_rec.comp v₀_rec v₂_rec)
      (list_cons.comp (commutator_rec.comp v₁_rec v₂_rec) (const [])))

private theorem rowRelators_rec : Primrec rowRelators := by
  have hs : Primrec fun r : RowCode => (rowVars r).map square :=
    list_map rowVars_rec ((square_rec.comp snd).to₂)
  have hj : Primrec fun r : RowCode => (rowVars r).map (commutator none) :=
    list_map rowVars_rec ((commutator_rec.comp (const none) snd).to₂)
  have hp : Primrec fun r : RowCode => [rowProduct r] :=
    list_cons.comp rowProduct_rec (const [])
  exact list_append.comp (list_append.comp (list_append.comp hp rowCommutators_rec) hs) hj

theorem words_rec : Primrec words :=
  list_cons.comp (const (square none)) (list_flatMap Primrec.id ((rowRelators_rec.comp snd).to₂))

def support (L : List RowCode) : Finset Letter :=
  ((words L).flatMap (List.map Prod.fst)).toFinset

abbrev Gen (L : List RowCode) := Option {n : ℕ // some n ∈ support L}

def includeGen (L : List RowCode) (s : Gen L) : Letter := s.map Subtype.val

def restrictGen (L : List RowCode) : Letter → Gen L
  | none => none
  | some n => if h : some n ∈ support L then some ⟨n, h⟩ else none

theorem finite_gen (L : List RowCode) : Finite (Gen L) := by
  let e : {n : ℕ // some n ∈ support L} → ↥(support L) := fun n => ⟨some n.val, n.2⟩
  let : Finite {n : ℕ // some n ∈ support L} :=
    Finite.of_injective e (fun _ _ h => Subtype.ext (Option.some.inj (congrArg Subtype.val h)))
  infer_instance

def rename {V A : Type} (f : V → A) (w : Word V) : Word A :=
  w.map fun t => (f t.1, t.2)

def finiteWords (L : List RowCode) : List (Word (Gen L)) :=
  (words L).map (rename (restrictGen L))

def finiteJ (L : List RowCode) : Word (Gen L) := rename (restrictGen L) J

abbrev SolutionGroup (L : List RowCode) := PresentedGroup (relators (finiteWords L))

def marked (L : List RowCode) : SolutionGroup L :=
  PresentedGroup.mk (relators (finiteWords L)) (FreeGroup.mk (finiteJ L))

private theorem kills_rename {V A : Type} (f : V → A) (R : List (Word V)) (w : Word V)
    (h : Kills R w) : Kills (R.map (rename f)) (rename f w) := by
  have hh : Set.MapsTo (FreeGroup.map f) (relators R) (relators (R.map (rename f))) := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨rename f r, List.mem_map_of_mem hr, ?_⟩
    exact (show FreeGroup.map f (FreeGroup.mk r) = FreeGroup.mk (rename f r) from
      FreeGroup.map.mk).symm
  let q := PresentedGroup.map (FreeGroup.map f) hh
  unfold Kills
  rw [show FreeGroup.mk (rename f w) = FreeGroup.map f (FreeGroup.mk w) from
    (show FreeGroup.map f (FreeGroup.mk w) = FreeGroup.mk (rename f w) from
      FreeGroup.map.mk).symm]
  change q (PresentedGroup.mk (relators R) (FreeGroup.mk w)) = 1
  rw [h, map_one]

private theorem include_restrict (L : List RowCode) (g : Letter) (hg : g ∈ support L) :
    includeGen L (restrictGen L g) = g := by
  cases g with
  | none => rfl
  | some g => simp [includeGen, restrictGen, hg]

private theorem rename_cancel (L : List RowCode) (w : W) (h : w ∈ words L) :
    rename (includeGen L) (rename (restrictGen L) w) = w := by
  unfold rename
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  rintro ⟨g,b⟩ hg
  have hm : g ∈ support L := by
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨w, h, List.mem_map.mpr ⟨(g,b), hg, rfl⟩⟩
  simp [include_restrict L g hm]

theorem finiteJ_killed_iff (L : List RowCode) :
    marked L = 1 ↔ Kills (words L) J := by
  refine ⟨fun h => ?_, fun h => kills_rename (restrictGen L) _ _ h⟩
  have h' := kills_rename (includeGen L) (finiteWords L) (finiteJ L) h
  have hw : (finiteWords L).map (rename (includeGen L)) = words L := by
    unfold finiteWords
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (words L)]
    exact List.map_congr_left fun w hw => rename_cancel L w hw
  have hj : rename (includeGen L) (finiteJ L) = J := rfl
  rwa [hw, hj] at h'

/-- Uniform self-code for the actual emitted solution groups. Halting
completeness is supplied as its exact marked-group consequence. -/
theorem exists_compiler_no_marked (emit : Program → List RowCode) (he : Computable emit)
    (hYes : ∀ p, (p.eval 0).Dom → marked (emit p) ≠ 1) :
    ∃ p : Program, ¬ (p.eval 0).Dom ∧ marked (emit p) ≠ 1 := by
  obtain ⟨p, hn, hJ⟩ := exists_nonhalting_mark_survives (words ∘ emit) (fun _ => J)
    (words_rec.to_comp.comp he) (Computable.const J)
    (fun p hp hJ => hYes p hp ((finiteJ_killed_iff (emit p)).mpr hJ))
  exact ⟨p, hn, fun h => hJ ((finiteJ_killed_iff (emit p)).mp h)⟩

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearWireGroup
