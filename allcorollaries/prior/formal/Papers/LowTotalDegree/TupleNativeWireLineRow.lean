module

public import Papers.LowTotalDegree.TupleNativeWireHorner
public import Papers.LowTotalDegree.TupleNativeWireReplies
import Mathlib.Tactic

/-! Read a particular answer-index row of an actual Alice line reply and
evaluate that row using the same counted field Horner expression. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Public row width and row index, followed by modulus, evaluation point,
and the exact parsed line reply's flat list of field coefficient words. -/
abbrev NativeLineRowInput := (ℕ × ℕ) × NativeHornerInput

def nativeLineRowEncoding : NativeLineRowInput ↪ List Bool :=
  encPair (encPair encUnary encUnary) nativeHornerEncoding

def nativeLineRowHorner (p : NativeLineRowInput) : List Bool :=
  nativeWireHorner (p.2.1,(p.2.2.drop (p.1.1 * p.1.2)).take p.1.1)

theorem nativeLineRowHorner_polytime :
    ComputableInPolyTime nativeLineRowHorner nativeLineRowEncoding encBits := by
  apply nativeWireHorner_polytime.comp
  unfold nativeLineRowEncoding nativeHornerEncoding
  fun_prop

private theorem nativeSliceFlatten {α : Type} (rows : List (List α)) (d : ℕ) (j : ℕ)
    (hr : ∀ r ∈ rows, r.length = d) (hj : j < rows.length) :
    (rows.flatten.drop (d * j)).take d = rows[j] := by
  induction rows generalizing j with
  | nil => simp at hj
  | cons a rows ih =>
    have ha : a.length = d := hr a (List.mem_cons_self)
    cases j with
    | zero => simp [List.take_left' ha]
    | succ j =>
      rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm (d * j) d, ← List.drop_drop,
        List.drop_left' ha]
      exact ih j (fun r hm => hr r (List.mem_cons_of_mem _ hm)) (by simpa using hj)

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s

private theorem nativeLineRows_flatten (c : AnswerIndex h → Fin (4 * h + 1) → Bits) :
    (nativeTypedAliceRows (m := m) (s := s) (.line c)).2 =
      (List.ofFn (fun i : Fin (5 + h) =>
        List.ofFn (fun j : Fin (4 * h + 1) =>
          residueBoolWord (c (finSumFinEquiv.symm i) j)))).flatten := by
  simp only [nativeTypedAliceRows]
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hij : (⟨i.val * (4 * h + 1) + j.val, by
      have := j.isLt
      have := Nat.mul_le_mul_right (4 * h + 1) i.isLt
      rw [Nat.succ_mul] at this
      omega⟩ : Fin ((5 + h) * (4 * h + 1))) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * (4 * h + 1) + j.val = j.val + (4 * h + 1) * i.val
    ac_rfl
  rw [hij, Equiv.symm_apply_apply]

theorem nativeLineRowHorner_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (x : Bits) (c : AnswerIndex h → Fin (4 * h + 1) → Bits) (i : AnswerIndex h) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeLineRowHorner ((4 * h + 1,(finSumFinEquiv i).val),
      ((residueBoolWord modulus,residueBoolWord x),
        (nativeTypedAliceRows (m := m) (s := s) (.line c)).2)) =
      residueBoolWord (chargedFieldExpr modulus (wireHorner x (4 * h + 1) (c i))).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let rows : List (List (List Bool)) := List.ofFn (fun j : Fin (5 + h) =>
    List.ofFn (fun t : Fin (4 * h + 1) => residueBoolWord (c (finSumFinEquiv.symm j) t)))
  have hr : ∀ r ∈ rows, r.length = 4 * h + 1 := by
    intro r hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    simp
  have hi : (finSumFinEquiv i).val < rows.length := by
    simp [rows]
  unfold nativeLineRowHorner
  dsimp only
  rw [nativeLineRows_flatten, nativeSliceFlatten rows (4 * h + 1) (finSumFinEquiv i).val hr hi]
  simp only [rows, List.getElem_ofFn]
  change nativeWireHorner ((residueBoolWord modulus,residueBoolWord x),List.ofFn (fun t =>
    residueBoolWord (c (finSumFinEquiv.symm (finSumFinEquiv i)) t))) = _
  rw [Equiv.symm_apply_apply]
  exact nativeWireHorner_counted modulus hm x (c i)

/-- On an actual accepted line packet the native parser and arithmetic path
together produce precisely the original counted value of that row. -/
theorem nativeParseLineRowHorner_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (x : Bits) (c : AnswerIndex h → Fin (4 * h + 1) → Bits) (i : AnswerIndex h) :
    let _ := searchedExecutableBinaryField h s modulus hm
    (nativeParseAliceReply ((h,E),
      nativeBoolPacket (binaryAliceReplyPacket (m := m) (s := s) (.line c)))).map (fun r =>
        nativeLineRowHorner ((4 * h + 1,(finSumFinEquiv i).val),
          ((residueBoolWord modulus,residueBoolWord x),r.2))) =
      some (residueBoolWord (chargedFieldExpr modulus (wireHorner x (4 * h + 1) (c i))).1) := by
  rw [nativeParseAliceReply_compatible, parseBinaryAliceReply_encode, Option.map_some,
    Option.map_some, nativeLineRowHorner_counted modulus hm]

end Papers.LowTotalDegree.Tuple
