import GadgetEnumeration
import Mathlib.Data.Nat.Pairing

/-! Numeric names that keep precisely the public names shared. In particular the
only shared marker-gadget variable is its public j, not a separately emitted
duplicate. Every private slot carries its word occurrence, not word equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word Letter)
open HaltingLCS.LocalWord
open HaltingLCS.LocalWeighted
open BaseSlofstraCompiler

def bitCode (b : Bool) : ℕ := if b then 1 else 0

theorem bitCode_injective : Function.Injective bitCode := by
  intro a b h
  cases a <;> cases b <;> simp [bitCode] at *

def letterCode : Letter ℕ → ℕ
  | .inl (i,b) => Nat.pair 0 (Nat.pair i (bitCode b))
  | .inr b => Nat.pair 1 (bitCode b)

private theorem first_pair (a b : ℕ) : (Nat.unpair (Nat.pair a b)).1 = a := by simp
private theorem second_pair (a b : ℕ) : (Nat.unpair (Nat.pair a b)).2 = b := by simp

theorem letterCode_injective : Function.Injective letterCode := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨a,s⟩ := a
      obtain ⟨b,t⟩ := b
      simp only [letterCode, Nat.pair_eq_pair, true_and] at h
      rw [h.1, bitCode_injective h.2]
    | inr b => simp [letterCode, Nat.pair_eq_pair] at h
  | inr a =>
    cases b with
    | inl b => simp [letterCode, Nat.pair_eq_pair] at h
    | inr b =>
      simp only [letterCode, Nat.pair_eq_pair, true_and] at h
      rw [bitCode_injective h]

def publicCode (l : Letter ℕ) := Nat.pair 0 (letterCode l)
def privateCode (scope slot : ℕ) := Nat.pair 1 (Nat.pair scope slot)
def markerCode (slot : ℕ) := Nat.pair 2 slot

theorem publicCode_injective : Function.Injective publicCode := by
  intro a b h
  exact letterCode_injective (by simpa [publicCode] using congrArg (fun k => (Nat.unpair k).2) h)

theorem privateCode_iff {s t i j : ℕ} : privateCode s i = privateCode t j ↔ s = t ∧ i = j := by
  simp [privateCode, Nat.pair_eq_pair]

theorem markerCode_injective : Function.Injective markerCode := by
  intro a b h
  simpa [markerCode, Nat.pair_eq_pair] using h

theorem public_ne_private (l : Letter ℕ) (s i : ℕ) : publicCode l ≠ privateCode s i := by
  simp [publicCode, privateCode, Nat.pair_eq_pair]

theorem public_ne_marker (l : Letter ℕ) (i : ℕ) : publicCode l ≠ markerCode i := by
  simp [publicCode, markerCode, Nat.pair_eq_pair]

theorem private_ne_marker (s i j : ℕ) : privateCode s i ≠ markerCode j := by
  simp [privateCode, markerCode, Nat.pair_eq_pair]

def scopeId {m : ℕ} : Fin m ⊕ Unit → ℕ
  | .inl r => r.val
  | .inr _ => m

theorem scopeId_inj {m : ℕ} : Function.Injective (@scopeId m) := by
  intro s t h
  cases s with
  | inl s =>
    cases t with
    | inl t => exact congrArg Sum.inl (Fin.ext h)
    | inr t => exact (s.isLt.ne h).elim
  | inr s =>
    cases t with
    | inl t => exact (t.isLt.ne h.symm).elim
    | inr t => cases s; cases t; rfl

instance supportedWordVarDecEq {I : Type} [DecidableEq I] (w : List I) :
    DecidableEq (LVar (Names w) (supportedWord w).length) := by
  let _ : DecidableEq (Names w) := inferInstanceAs (DecidableEq {i : I // i ∈ w.toFinset})
  let _ : DecidableEq (ConjIdx (Names w) (supportedWord w).length) :=
    inferInstanceAs (DecidableEq (Names w ⊕ ((Names w × Bool) ⊕
      (Bool × Fin (supportedWord w).length))))
  unfold LVar
  infer_instance

def wordSlot {I : Type} [DecidableEq I] (w : List I)
    (v : LVar (Names w) (supportedWord w).length) : ℕ :=
  ((supportedVars w).equiv.symm v).val

theorem wordSlot_inj {I : Type} [DecidableEq I] (w : List I) :
    Function.Injective (wordSlot w) := by
  intro a b h
  exact (supportedVars w).equiv.symm.injective (Fin.ext h)

def markerSlot (v : MarkerVar) : ℕ :=
  ((finalVars markerVars Enumeration.unit).equiv.symm v).val

theorem markerSlot_inj : Function.Injective markerSlot := by
  intro a b h
  exact (finalVars markerVars Enumeration.unit).equiv.symm.injective (Fin.ext h)

variable {m : ℕ} (rels : Fin m → Word ℕ) (W : Word ℕ)

def globalCode : GlobalVar rels W → ℕ
  | .inl (.inl l) => publicCode l
  | .inl (.inr ⟨k,v⟩) => privateCode (scopeId k) (wordSlot (rewritten rels W k) v.val)
  | .inr v => markerCode (markerSlot v.val)

theorem globalCode_inj : Function.Injective (globalCode rels W) := by
  rintro ((a|⟨i,a⟩)|a) ((b|⟨j,b⟩)|b) h
  · exact congrArg (fun x => Sum.inl (Sum.inl x)) (publicCode_injective h)
  · exact (public_ne_private _ _ _ h).elim
  · exact (public_ne_marker _ _ h).elim
  · exact (public_ne_private _ _ _ h.symm).elim
  · have h' := privateCode_iff.mp h
    have hij := scopeId_inj h'.1
    subst j
    cases Subtype.ext (wordSlot_inj _ h'.2)
    rfl
  · exact (private_ne_marker _ _ _ h).elim
  · exact (public_ne_marker _ _ h.symm).elim
  · exact (private_ne_marker _ _ _ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (markerSlot_inj (markerCode_injective h)))

def globalEmbedding : GlobalVar rels W ↪ ℕ := ⟨globalCode rels W, globalCode_inj rels W⟩

theorem globalCode_word_public (k : Fin m ⊕ Unit) (i : Names (rewritten rels W k)) :
    globalCode rels W (wordName rels W k (publicName (supportedWord (rewritten rels W k)) i)) =
      publicCode i.val := by
  rw [wordName_public]
  rfl

theorem globalCode_marker_public :
    globalCode rels W (markerName rels W LocalMarker.publicJ) =
      publicCode (HaltingGroupWitness.j ℕ) := by
  rw [markerName_public]
  rfl

theorem marker_code_characterization (v : MarkerVar) :
    globalCode rels W (markerName rels W v) = publicCode (HaltingGroupWitness.j ℕ) ↔
      v = LocalMarker.publicJ := by
  rw [← globalCode_marker_public rels W]
  exact (globalCode_inj rels W).eq_iff.trans (markerName_injective rels W).eq_iff

end HaltingLCS.NativeLocalTemplates
