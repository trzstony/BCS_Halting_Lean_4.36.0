import HaltingLCSLocalFiniteCompleteness
import HaltingLCSLocalWordSize
import Papers.LowTotalDegree.BCSHalting.HaltingLCSLocalSystemWeights

/-! The three kinds of systems in §9.1 form an actual dependent finite
layout, with a separate occurrence for each row and shared names only
for original involutions. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace HaltingLCS.LocalWeighted

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraCompiler LocalWord
open HaltingGroupWitness (Letter Word markedRelators)

variable {I R : Type} [DecidableEq I]
variable (rels : R → Word I) (W : Word I)

abbrev rewritten := markedRelators rels W
abbrev WordRow (k : R ⊕ Unit) :=
  LRow (Names (rewritten rels W k)) (supportedWord (rewritten rels W k)).length
abbrev WordVar (k : R ⊕ Unit) :=
  LVar (Names (rewritten rels W k)) (supportedWord (rewritten rels W k)).length

abbrev MarkerVar := FinalVar LocalMarker.Var Unit
abbrev MarkerRow := FinalRow (Fin 4) LocalMarker.Var Unit
abbrev MarkerAux := {v : MarkerVar // v ≠ LocalMarker.publicJ}
abbrev GlobalVar := FamilyCompiledName (rewritten rels W) ⊕ MarkerAux

def localRow : R ⊕ Bool → Type
  | .inl r => WordRow rels W (.inl r)
  | .inr false => WordRow rels W (.inr ())
  | .inr true => MarkerRow

def localVar : R ⊕ Bool → Type
  | .inl r => WordVar rels W (.inl r)
  | .inr false => WordVar rels W (.inr ())
  | .inr true => MarkerVar

instance localRowFintype (k : R ⊕ Bool) : Fintype (localRow rels W k) := by
  rcases k with k | (_ | _)
  · exact inferInstanceAs (Fintype (WordRow rels W (.inl k)))
  · exact inferInstanceAs (Fintype (WordRow rels W (.inr ())))
  · exact inferInstanceAs (Fintype MarkerRow)

instance localRowDecEq (k : R ⊕ Bool) : DecidableEq (localRow rels W k) := by
  rcases k with k | (_ | _)
  · change DecidableEq (WordRow rels W (.inl k))
    let _ : DecidableEq (Names (rewritten rels W (.inl k))) :=
      inferInstanceAs (DecidableEq {i : Letter I // i ∈ (rewritten rels W (.inl k)).toFinset})
    let _ : DecidableEq (ConjIdx (Names (rewritten rels W (.inl k)))
        (supportedWord (rewritten rels W (.inl k))).length) :=
      inferInstanceAs (DecidableEq (Names (rewritten rels W (.inl k)) ⊕
        ((Names (rewritten rels W (.inl k)) × Bool) ⊕
          (Bool × Fin (supportedWord (rewritten rels W (.inl k))).length))))
    infer_instance
  · change DecidableEq (WordRow rels W (.inr ()))
    let _ : DecidableEq (Names (rewritten rels W (.inr ()))) :=
      inferInstanceAs (DecidableEq {i : Letter I // i ∈ (rewritten rels W (.inr ())).toFinset})
    let _ : DecidableEq (ConjIdx (Names (rewritten rels W (.inr ())))
        (supportedWord (rewritten rels W (.inr ()))).length) :=
      inferInstanceAs (DecidableEq (Names (rewritten rels W (.inr ())) ⊕
        ((Names (rewritten rels W (.inr ())) × Bool) ⊕
          (Bool × Fin (supportedWord (rewritten rels W (.inr ()))).length))))
    infer_instance
  · exact inferInstanceAs (DecidableEq MarkerRow)

instance localVarDecEq (k : R ⊕ Bool) : DecidableEq (localVar rels W k) := by
  rcases k with k | (_ | _)
  · change DecidableEq (WordVar rels W (.inl k))
    let _ : DecidableEq (Names (rewritten rels W (.inl k))) :=
      inferInstanceAs (DecidableEq {i : Letter I // i ∈ (rewritten rels W (.inl k)).toFinset})
    let _ : DecidableEq (ConjIdx (Names (rewritten rels W (.inl k)))
        (supportedWord (rewritten rels W (.inl k))).length) :=
      inferInstanceAs (DecidableEq (Names (rewritten rels W (.inl k)) ⊕
        ((Names (rewritten rels W (.inl k)) × Bool) ⊕
          (Bool × Fin (supportedWord (rewritten rels W (.inl k))).length))))
    infer_instance
  · change DecidableEq (WordVar rels W (.inr ()))
    let _ : DecidableEq (Names (rewritten rels W (.inr ()))) :=
      inferInstanceAs (DecidableEq {i : Letter I // i ∈ (rewritten rels W (.inr ())).toFinset})
    let _ : DecidableEq (ConjIdx (Names (rewritten rels W (.inr ())))
        (supportedWord (rewritten rels W (.inr ()))).length) :=
      inferInstanceAs (DecidableEq (Names (rewritten rels W (.inr ())) ⊕
        ((Names (rewritten rels W (.inr ())) × Bool) ⊕
          (Bool × Fin (supportedWord (rewritten rels W (.inr ()))).length))))
    infer_instance
  · exact inferInstanceAs (DecidableEq MarkerVar)

instance localRowNonempty (k : R ⊕ Bool) : Nonempty (localRow rels W k) := by
  rcases k with k | (_ | _)
  · exact ⟨.inl (.inr (.inr (.inl (.s))))⟩
  · exact ⟨.inl (.inr (.inr (.inl (.s))))⟩
  · exact ⟨.inl (.inl 0)⟩

abbrev GlobalRow := Σ k, localRow rels W k

def localLayout : (k : R ⊕ Bool) → Layout (localRow rels W k) (localVar rels W k)
  | .inl r => LocalWord.layout (supportedWord (rewritten rels W (.inl r)))
  | .inr false => LocalWord.layout (supportedWord (rewritten rels W (.inr ())))
  | .inr true => LocalMarker.layout

def original (j : Letter I) : GlobalVar rels W := .inl (.inl j)

def wordName (k : R ⊕ Unit) (x : WordVar rels W k) : GlobalVar rels W :=
  .inl (scopedName (rewritten rels W) k x)

def markerName (x : MarkerVar) : GlobalVar rels W :=
  if h : x = LocalMarker.publicJ then original rels W (HaltingGroupWitness.j I)
    else .inr ⟨x, h⟩

@[simp] theorem wordName_public (k : R ⊕ Unit) (i : Names (rewritten rels W k)) :
    wordName rels W k (publicName (supportedWord (rewritten rels W k)) i) =
      original rels W i.val := by
  simp [wordName, original, scopedName_public]

@[simp] theorem markerName_public :
    markerName rels W LocalMarker.publicJ = original rels W (HaltingGroupWitness.j I) := by
  simp [markerName]

theorem wordName_injective (k : R ⊕ Unit) : Function.Injective (wordName rels W k) :=
  fun _ _ h => scopedName_injective _ k (Sum.inl.inj h)

theorem markerName_injective : Function.Injective (markerName rels W) := by
  intro x y h
  unfold markerName at h
  split at h <;> split at h
  · exact ‹x = LocalMarker.publicJ›.trans ‹y = LocalMarker.publicJ›.symm
  · cases h
  · cases h
  · exact congrArg Subtype.val (Sum.inr.inj h)

theorem word_marker_agreement (k : R ⊕ Unit) (x : WordVar rels W k) (y : MarkerVar)
    (h : wordName rels W k x = markerName rels W y) :
    y = LocalMarker.publicJ ∧ ∃ i : Names (rewritten rels W k),
      i.val = HaltingGroupWitness.j I ∧ x = publicName (supportedWord (rewritten rels W k)) i := by
  by_cases hy : y = LocalMarker.publicJ
  · subst y
    rw [markerName_public] at h
    refine ⟨rfl, ?_⟩
    cases hx : readPublic (supportedWord (rewritten rels W k)) x with
    | none =>
      unfold wordName at h
      rw [scopedName_private _ _ ⟨x, hx⟩] at h
      cases Sum.inl.inj h
    | some i =>
      have hxi := (readPublic_eq_some _ _ _).mp hx
      rw [hxi, wordName_public] at h
      exact ⟨i, Sum.inl.inj (Sum.inl.inj h), hxi⟩
  · simp [markerName, hy, wordName] at h

def localEmbedding : (k : R ⊕ Bool) → localVar rels W k ↪ GlobalVar rels W
  | .inl r => ⟨wordName rels W (.inl r), wordName_injective rels W (.inl r)⟩
  | .inr false => ⟨wordName rels W (.inr ()), wordName_injective rels W (.inr ())⟩
  | .inr true => ⟨markerName rels W, markerName_injective rels W⟩

def layout : Layout (GlobalRow rels W) (GlobalVar rels W) :=
  LocalGluing.gluedLayout (localLayout rels W) (localEmbedding rels W)

instance globalNonempty : Nonempty (GlobalRow rels W) :=
  ⟨⟨.inr true, .inl (.inl 0)⟩⟩

theorem marker_support_card (r : MarkerRow) : (LocalMarker.layout.support r).card = 3 := by
  rcases r with ((i | ex) | ex)
  · simp [LocalMarker.layout, compile, sixLayout, niceLayout, adjoin,
      LocalMarker.markerRows, triple_card]
  · simp [LocalMarker.layout, compile, sixLayout, niceLayout, adjoin, triple_card]
  · simp [LocalMarker.layout, compile, sixLayout, adjoin, triple_card]

theorem support_card (r : GlobalRow rels W) : ((layout rels W).support r).card = 3 := by
  change (((localLayout rels W r.1).support r.2).map (localEmbedding rels W r.1)).card = _
  rw [Finset.card_map]
  rcases r with ⟨r | (_ | _), q⟩
  · exact LocalWord.row_support_card _ q
  · exact LocalWord.row_support_card _ q
  · exact marker_support_card q

section Rows

variable [Fintype R] [DecidableEq R]

def systemRows (s : R ⊕ Bool) : Finset (GlobalRow rels W) :=
  univ.map ⟨Sigma.mk s, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

@[simp] theorem mem_systemRows (s : R ⊕ Bool) (r : GlobalRow rels W) :
    r ∈ systemRows rels W s ↔ r.1 = s := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact (congrArg Sigma.fst hi).symm
  · rcases r with ⟨s', r⟩
    intro h
    change s' = s at h
    subst s'
    exact Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩

@[simp] theorem card_systemRows (s : R ⊕ Bool) :
    (systemRows rels W s).card = Fintype.card (localRow rels W s) := by
  simp [systemRows]

theorem systemRows_nonempty (s : R ⊕ Bool) :
    (systemRows rels W s).Nonempty := by
  obtain ⟨r⟩ : Nonempty (localRow rels W s) := inferInstance
  exact ⟨⟨s, r⟩, (mem_systemRows rels W _ _).2 rfl⟩

theorem systemRows_disjoint {s t : R ⊕ Bool} (h : s ≠ t) :
    Disjoint (systemRows rels W s) (systemRows rels W t) := by
  rw [Finset.disjoint_left]
  intro r hs ht
  exact h (((mem_systemRows rels W _ _).1 hs).symm.trans ((mem_systemRows rels W _ _).1 ht))

end Rows

end HaltingLCS.LocalWeighted
