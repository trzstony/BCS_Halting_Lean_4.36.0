module

public import Papers.LowTotalDegree.TupleSourceClauseFormat
public import Papers.LowTotalDegree.TupleVerifierSoundness
import Mathlib.Tactic

/-! Exact bridge from the source describer's padded binary tapes and native
numeric addresses to the tuple verifier's answer-array hypothesis. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

/-- The source decoupled describer uses 00 for zero, 01 for one, and 10 for a
blank cell. The unused boundary-cell code 11 is never in an answer tape. -/
def sourceAnswerCell : Option Bool → Bool × Bool
  | some false => (false, false)
  | some true => (false, true)
  | none => (true, false)

theorem sourceAnswerCell_injective : Function.Injective sourceAnswerCell := by
  decide

def sourceTapeBit (a : List Bool) (p : ℕ) : Bool :=
  if p % 2 = 0 then (sourceAnswerCell a[p / 2]?).1 else (sourceAnswerCell a[p / 2]?).2

/-- Two distinct bounded answer strings differ somewhere in the first 2T tape
bits, even when one string is a proper prefix of the other. -/
theorem sourceTapeBits_injective_of_prefix {T : ℕ} {a b : List Bool}
    (ha : a.length ≤ T) (hb : b.length ≤ T)
    (h : ∀ p : Fin (2 * T), sourceTapeBit a p = sourceTapeBit b p) : a = b := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < T
  · have h₀ := h ⟨2 * j, by omega⟩
    have h₁ := h ⟨2 * j + 1, by omega⟩
    change sourceTapeBit a (2 * j) = sourceTapeBit b (2 * j) at h₀
    change sourceTapeBit a (2 * j + 1) = sourceTapeBit b (2 * j + 1) at h₁
    have hdiv : (2 * j + 1) / 2 = j := by omega
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    have hdiv₀ : (2 * j) / 2 = j := by omega
    have hmod₀ : (2 * j) % 2 = 0 := by omega
    simp only [sourceTapeBit, hdiv₀, hmod₀] at h₀
    simp only [sourceTapeBit, hdiv, hmod, one_ne_zero, ite_false] at h₁
    exact sourceAnswerCell_injective (Prod.ext h₀ h₁)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

abbrev SourceAnswer (T : ℕ) := {a : List Bool // a.length ≤ T}

/-- Pad the source string to its full numeric address domain and pull it to
the exact least-significant-bit-first address used by the tuple verifier. -/
noncomputable def sourceAnswerArray (m T : ℕ) (a : SourceAnswer T) : (Fin m → Bool) → Bool :=
  fun y => sourceTapeBit a.val ((sourceAddressEquiv m).symm y).val

theorem sourceAnswerArray_injective {m T : ℕ} (hwidth : 2 * T ≤ 2 ^ m) :
    Function.Injective (sourceAnswerArray m T) := by
  intro a b h
  apply Subtype.ext
  apply sourceTapeBits_injective_of_prefix a.2 b.2
  intro p
  let i : Fin (2 ^ m) := ⟨p.val, p.isLt.trans_le hwidth⟩
  have hi := congrFun h (sourceAddressEquiv m i)
  simpa only [sourceAnswerArray, Equiv.symm_apply_apply] using hi

variable {U : Type} {s T : ℕ}

abbrev NativeSourceTables (m : Fin 5 → ℕ) := (i : Fin 5) → Fin (2 ^ m i) → Bool

/-- The source assumption in native index format, without interchanging the
two answer tapes. It is exactly the part a decoupled describer must supply. -/
structure NativeSourceCircuitSpec (m : Fin 5 → ℕ) (gs : U → List RawClauseGate)
    (accept : U → SourceAnswer T → SourceAnswer T → Prop) : Prop where
  describes (u : U) (b₀ : Fin (2 ^ m 0) → Bool) (b₁ : Fin (2 ^ m 1) → Bool) :
    (∃ w : NativeSourceTables m, w 0 = b₀ ∧ w 1 = b₁ ∧
      ∀ (a : (i : Fin 5) → Fin (2 ^ m i)) o,
        RawClauseGate.evalList (gs u)
          (fun i => if hi : i < clauseInputCount m then sourceIndexedClause m a o ⟨i, hi⟩
            else false) = true → ∃ i, w i (a i) = o i) ↔
      ∃ a b : SourceAnswer T, (∀ i : Fin (2 ^ m 0), b₀ i = sourceTapeBit a.val i.val) ∧
        (∀ i : Fin (2 ^ m 1), b₁ i = sourceTapeBit b.val i.val) ∧ accept u a b

noncomputable def nativeSourceToAnswerCircuit (m : Fin 5 → ℕ) (hs : 0 < s)
    (gs : U → List RawClauseGate) (accept : U → SourceAnswer T → SourceAnswer T → Prop)
    (hg : ∀ u, RawClauseGate.ValidList (gs u) (clauseInputCount m))
    (hn : ∀ u, 0 < (gs u).length) (hl : ∀ u, (gs u).length ≤ s)
    (hwidth₀ : 2 * T ≤ 2 ^ m 0) (hwidth₁ : 2 * T ≤ 2 ^ m 1)
    (src : NativeSourceCircuitSpec m gs accept) :
    AnswerCircuit (canonicalFiveLayout m s)
      (fun u => (RawClauseGate.compile (gs u) (clauseInputCount m) s hs).toCheck
        (by unfold clauseInputCount; omega)) accept where
  encode₁ := sourceAnswerArray (m 0) T
  encode₂ := sourceAnswerArray (m 1) T
  injective₁ := sourceAnswerArray_injective hwidth₀
  injective₂ := sourceAnswerArray_injective hwidth₁
  extend u a b hab := by
    obtain ⟨w, hw₀, hw₁, hc⟩ := (src.describes u
      (fun i => sourceTapeBit a.val i.val) (fun i => sourceTapeBit b.val i.val)).mpr
        ⟨a, b, fun _ => rfl, fun _ => rfl, hab⟩
    refine ⟨pullSourceTables m w, ?_, ?_, ?_⟩
    · exact (raw_lowered_satisfies_indexed_iff m hs _ (hg u) (hn u) (hl u) w).mpr hc
    · unfold pullSourceTables sourceAnswerArray
      rw [hw₀]
    · unfold pullSourceTables sourceAnswerArray
      rw [hw₁]
  read u w hw := by
    let v (i : Fin 5) (j : Fin (2 ^ m i)) := w i (sourceAddressEquiv (m i) j)
    have he : pullSourceTables m v = w := by
      funext i a
      simp only [v, pullSourceTables, Equiv.apply_symm_apply]
    have hv := (raw_lowered_satisfies_indexed_iff m hs _ (hg u) (hn u) (hl u) v).mp
      (by rw [he]; exact hw)
    obtain ⟨a, b, ha, hb, hab⟩ := (src.describes u (v 0) (v 1)).mp ⟨v, rfl, rfl, hv⟩
    refine ⟨a, b, ?_, ?_, hab⟩
    · funext y
      calc
        _ = v 0 ((sourceAddressEquiv (m 0)).symm y) := (ha _).symm
        _ = w 0 y := congrFun (congrFun he 0) y
    · funext y
      calc
        _ = v 1 ((sourceAddressEquiv (m 1)).symm y) := (hb _).symm
        _ = w 1 y := congrFun (congrFun he 1) y

end Papers.LowTotalDegree.Tuple
