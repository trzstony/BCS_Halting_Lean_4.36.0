module

public import Papers.LowTotalDegree.TupleNativeMIPREPaddedDescriber
public import Papers.LowTotalDegree.TupleSourceTapeEncoding
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! The actual MIPRE clauses and the tuple verifier's indexed clauses use the
same least-significant-bit-first bytes and the same disjunction of five
literals. This connects the padded describer's semantic promise to the
verified source-array format. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRE.SAT Finset

def nativeMIPREClause (w : ℕ) (a : Fin 5 → Fin (2 ^ w)) (o : Fin 5 → Bool) :
    Clause5 (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 ^ w)) :=
  ⟨⟨a 0,o 0⟩,⟨a 1,o 1⟩,⟨a 2,o 2⟩,⟨a 3,o 3⟩,⟨a 4,o 4⟩⟩

theorem nativeMIPREClauseWire (w : ℕ) (a : Fin 5 → Fin (2 ^ w)) (o : Fin 5 → Bool) :
    List.ofFn (sourceIndexedClause (fun _ => w) a o) =
      clauseInput5 w w (nativeMIPREClause w a o) := by
  have hsum : (∑ _i : Fin 5, w) = 5 * w := by simp
  let f : Fin (5 * w) → Bool := fun k =>
    sourceIndexedClause (fun _ => w) a o (Fin.castAdd 5 (Fin.cast hsum.symm k))
  rw [List.ofFn_add (n := ∑ _i : Fin 5, w) (m := 5)]
  have hblock :
      (List.ofFn (fun i : Fin (∑ _j : Fin 5, w) =>
        sourceIndexedClause (fun _ => w) a o (i.castLE (Nat.le_add_right _ 5)))) = List.ofFn f := by
    apply List.ext_getElem
    · simp [hsum]
    · intro k h₁ h₂
      simp only [List.getElem_ofFn, f]
      rfl
  rw [hblock, List.ofFn_mul]
  have hf : (fun i : Fin 5 => List.ofFn fun j : Fin w =>
      f ⟨i * w + j, (Nat.add_lt_add_left j.isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)⟩) =
      fun i => bitsOfNat w (a i).val := by
    funext i
    unfold bitsOfNat
    apply congrArg List.ofFn
    funext j
    have hj : Fin.cast hsum.symm
        (⟨i * w + j, (Nat.add_lt_add_left j.isLt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)⟩ : Fin (5 * w)) =
        finSigmaFinEquiv (n := fun _ : Fin 5 => w) ⟨i, j⟩ := by
      apply Fin.ext
      simp [Nat.mul_comm]
    dsimp only [f]
    rw [hj, sourceIndexedClause_address]
    rfl
  rw [hf]
  simp only [sourceIndexedClause_sign, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, clauseInput5, nativeMIPREClause]
  simp [List.append_assoc]

private theorem nativeMIPRELiteral_true {V : Type} (w : V → Bool) (l : Lit V) :
    l.eval w = true ↔ w l.var = l.pos := by
  rcases l with ⟨j, p⟩
  cases p <;> cases h : w j <;> simp [Lit.eval, h]

theorem nativeMIPREClause_sat (w : ℕ) (a : Fin 5 → Fin (2 ^ w)) (o : Fin 5 → Bool)
    (v : Fin 5 → Fin (2 ^ w) → Bool) :
    (nativeMIPREClause w a o).eval (v 0) (v 1) (v 2) (v 3) (v 4) = true ↔
      ∃ i, v i (a i) = o i := by
  simp only [Clause5.eval, Bool.or_eq_true, nativeMIPRELiteral_true, nativeMIPREClause]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto

theorem nativeMIPREClause_eval (C : Circuit) (w : ℕ)
    (a : Fin 5 → Fin (2 ^ w)) (o : Fin 5 → Bool) :
    RawClauseGate.evalList (mipreRawGates C)
      (fun i => if hi : i < clauseInputCount (fun _ => w) then
        sourceIndexedClause (fun _ => w) a o ⟨i, hi⟩ else false) =
      C.evalBits (clauseInput5 w w (nativeMIPREClause w a o)) := by
  rw [mipreRawGates_eval, Circuit.evalBits, ← nativeMIPREClauseWire]
  congr 1
  funext i
  by_cases hi : i < clauseInputCount (fun _ => w)
  · rw [dite_eq_left hi, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi)]
    exact (List.getElem_ofFn _).symm
  · rw [dite_eq_right hi, List.getD_eq_default]
    simp only [List.length_ofFn]
    omega

theorem nativeMIPREFormula_sat (C : Circuit) (w : ℕ) (v : Fin 5 → Fin (2 ^ w) → Bool) :
    (C.formula5 w w).Sat (v 0) (v 1) (v 2) (v 3) (v 4) ↔
      ∀ a o, RawClauseGate.evalList (mipreRawGates C)
        (fun i => if hi : i < clauseInputCount (fun _ => w) then
          sourceIndexedClause (fun _ => w) a o ⟨i, hi⟩ else false) = true →
        ∃ i, v i (a i) = o i := by
  constructor
  · intro h a o he
    rw [nativeMIPREClause_eval] at he
    exact (nativeMIPREClause_sat w a o v).mp (h _ he)
  · intro h c hc
    let a : Fin 5 → Fin (2 ^ w) := ![c.l₁.var,c.l₂.var,c.l₃.var,c.l₄.var,c.l₅.var]
    let o : Fin 5 → Bool := ![c.l₁.pos,c.l₂.pos,c.l₃.pos,c.l₄.pos,c.l₅.pos]
    have he : nativeMIPREClause w a o = c := by cases c; rfl
    have hp := h a o (by rw [nativeMIPREClause_eval, he]; exact hc)
    exact he ▸ (nativeMIPREClause_sat w a o v).mpr hp

theorem nativeMIPRETapeBit_eq (a : List Bool) (i : ℕ) :
    tapeBits a i = sourceTapeBit a i := by
  unfold tapeBits sourceTapeBit
  cases a[i / 2]? with
  | none => rfl
  | some b => cases b <;> rfl

end Papers.LowTotalDegree.Tuple
