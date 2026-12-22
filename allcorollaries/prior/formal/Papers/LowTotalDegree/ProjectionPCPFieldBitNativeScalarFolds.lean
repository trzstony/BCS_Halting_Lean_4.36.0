module

public import Papers.LowTotalDegree.TupleNativeFieldFolds
public import Papers.LowTotalDegree.TupleBinaryExecutableField
import Mathlib.Tactic

/-! Native addition and multiplication folds in the chosen coefficient
field, independent of any particular verifier's layout or formula. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarFolds

open Papers.LowTotalDegree.Tuple Polynomial

local notation "Bit" => ZMod 2

def addWords {k : ℕ} : List (Vector Bit k) → Vector Bit k :=
  List.foldr residueAdd (residueZero Bit k)

def mulWords {k : ℕ} (m : Vector Bit (k + 1)) : List (Vector Bit k) → Vector Bit k :=
  List.foldr (residueMul m) (residueOne Bit k)

theorem nativeAddWords_exact {k : ℕ} (m : Vector Bit (k + 1)) (vs : List (Vector Bit k)) :
    nativeFieldFold ((false, k, residueBoolWord m), vs.map residueBoolWord) =
      residueBoolWord (addWords vs) := by
  unfold nativeFieldFold
  rw [List.foldl_reverse]
  induction vs with
  | nil => exact nativeBinaryZero_eq_residueBoolWord _
  | cons v vs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    simp only [nativeFieldFoldStep, nativeResidueAddition_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord])]
    rfl

theorem nativeMulWords_exact {k : ℕ} (m : Vector Bit (k + 1)) (vs : List (Vector Bit k)) :
    nativeFieldFold ((true, k, residueBoolWord m), vs.map residueBoolWord) =
      residueBoolWord (mulWords m vs) := by
  unfold nativeFieldFold
  rw [List.foldl_reverse]
  induction vs with
  | nil => exact nativeBinaryOne_eq_residueBoolWord _
  | cons v vs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    simp only [nativeFieldFoldStep, nativeBinaryFieldMul_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord])]
    rfl

theorem addWords_decode {k : ℕ} (m : Vector Bit (k + 1)) (vs : List (Vector Bit k)) :
    residueDecode m (addWords vs) = (vs.map (residueDecode m)).sum := by
  induction vs with
  | nil => exact residueZero_decode m
  | cons v vs ih =>
    simp only [addWords, List.foldr_cons, residueAdd_decode, List.map_cons, List.sum_cons]
    exact congrArg (residueDecode m v + ·) ih

theorem mulWords_decode {k : ℕ} (m : Vector Bit (k + 1)) (hk : 0 < k)
    (hLead : m.get (Fin.last k) = 1) (hm : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = k) (vs : List (Vector Bit k)) :
    residueDecode m (mulWords m vs) = (vs.map (residueDecode m)).prod := by
  induction vs with
  | nil => exact residueOne_decode m hk
  | cons v vs ih =>
    simp only [mulWords, List.foldr_cons, residueMul_decode m _ _ hLead hm hd,
      List.map_cons, List.prod_cons]
    exact congrArg (residueDecode m v * ·) ih

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarFolds
