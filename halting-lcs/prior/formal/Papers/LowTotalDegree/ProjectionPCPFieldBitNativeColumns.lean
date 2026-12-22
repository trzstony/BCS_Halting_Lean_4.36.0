module

public import Papers.LowTotalDegree.TupleNativeBinaryFieldMul
import Mathlib.Tactic

/-! Native projection evaluation columns in the field's coefficient
basis. A column is the monomial evaluation word times one basis vector. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple

abbrev FieldP := ℕ × List Bool

def fieldPEncoding : FieldP ↪ List Bool := encPair encUnary encBits

def basisWord (p : ℕ × ℕ) : List Bool :=
  (List.range p.1).map (fun j => decide (j = p.2))

theorem basisWord_polytime :
    ComputableInPolyTime basisWord (encPair encUnary encUnary) encBits := by
  unfold basisWord
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · fun_prop

def basisVector {k : ℕ} (i : Fin k) : Vector (ZMod 2) k :=
  Vector.ofFn fun j => if j = i then 1 else 0

theorem basisWord_exact {k : ℕ} (i : Fin k) :
    basisWord (k, i.val) = residueBoolWord (basisVector i) := by
  apply List.ext_getElem (by simp [basisWord, residueBoolWord])
  intro j h₁ h₂
  have hv (j : Fin k) : (basisVector i).get j = if j = i then 1 else 0 := by
    change (Vector.ofFn (fun a : Fin k => if a = i then (1 : ZMod 2) else 0))[j.val] = _
    exact Vector.getElem_ofFn j.isLt
  simp only [basisWord, List.getElem_map, List.getElem_range, residueBoolWord,
    List.getElem_ofFn, hv]
  by_cases h : j = i.val <;> simp [h, Fin.ext_iff]

def column (p : (FieldP × List Bool) × ℕ) : List Bool :=
  nativeBinaryFieldMul (p.1.1.2, basisWord (p.1.1.1, p.2), p.1.2)

def columnEncoding : ((FieldP × List Bool) × ℕ) ↪ List Bool :=
  encPair (encPair fieldPEncoding encBits) encUnary

theorem column_polytime : ComputableInPolyTime column columnEncoding encBits := by
  apply nativeBinaryFieldMul_polytime.comp
  unfold columnEncoding fieldPEncoding nativeMulEncoding
  have := basisWord_polytime
  fun_prop

def fieldRows (p : FieldP × List Bool) : List (List Bool) :=
  (List.range p.1.1).map (fun r => column (p, r))

theorem fieldRows_polytime :
    ComputableInPolyTime fieldRows (encPair fieldPEncoding encBits) (encList encBits) := by
  apply ComputableInPolyTime.mapWithInput _ column_polytime
  unfold fieldPEncoding
  fun_prop

theorem column_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k) (r : Fin k) :
    column (((k, residueBoolWord m), residueBoolWord v), r.val) =
      residueBoolWord (residueMul m (basisVector r) v) := by
  unfold column
  rw [basisWord_exact]
  exact nativeBinaryFieldMul_exact m (basisVector r) v

def fieldMatrix (p : FieldP × List (List Bool)) : List (List Bool) :=
  p.2.flatMap (fun power => fieldRows (p.1, power))

theorem fieldMatrix_polytime :
    ComputableInPolyTime fieldMatrix (encPair fieldPEncoding (encList encBits))
      (encList encBits) := by
  apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _)
  apply fieldRows_polytime.comp
  unfold fieldPEncoding
  fun_prop

theorem fieldRows_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k) :
    fieldRows ((k, residueBoolWord m), residueBoolWord v) =
      List.ofFn (fun r => residueBoolWord (residueMul m (basisVector r) v)) := by
  apply List.ext_getElem (by simp [fieldRows])
  intro j h₁ h₂
  simp only [fieldRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact column_exact m v ⟨j, by simpa [fieldRows] using h₁⟩

theorem fieldMatrix_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1))
    (powers : List (Vector (ZMod 2) k)) :
    fieldMatrix ((k, residueBoolWord m), powers.map residueBoolWord) =
      powers.flatMap (fun v =>
        List.ofFn (fun r => residueBoolWord (residueMul m (basisVector r) v))) := by
  simp only [fieldMatrix, List.flatMap_map, fieldRows_exact]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns
