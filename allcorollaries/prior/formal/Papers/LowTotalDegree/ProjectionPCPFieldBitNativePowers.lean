module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns
public import Papers.LowTotalDegree.TupleNativeFieldFolds
import Mathlib.Tactic

/-! Native powers and degree-by-basis columns for evaluating the encoded
field answer. This uses the actual coefficient field operations and
never builds an abstract finite-dimensional lookup table. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativePowers

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeColumns

abbrev PowerInput := (FieldP × List Bool) × ℕ

def powerEncoding : PowerInput ↪ List Bool :=
  encPair (encPair fieldPEncoding encBits) encUnary

def nativePower (p : PowerInput) : List Bool :=
  nativeFieldFold ((true, p.1.1), List.replicate p.2 p.1.2)

theorem nativePower_polytime :
    ComputableInPolyTime nativePower powerEncoding encBits := by
  apply nativeFieldFold_polytime.comp
  unfold powerEncoding fieldPEncoding nativeFieldFoldEncoding nativeFieldFoldContextEncoding
    nativeFieldParamsEncoding
  fun_prop

def residuePower {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k) :
    ℕ → Vector (ZMod 2) k
  | 0 => residueOne (ZMod 2) k
  | n + 1 => residueMul m v (residuePower m v n)

theorem nativePower_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k)
    (n : ℕ) :
    nativePower (((k, residueBoolWord m), residueBoolWord v), n) =
      residueBoolWord (residuePower m v n) := by
  unfold nativePower nativeFieldFold
  simp only [List.foldl_reverse]
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.foldr_nil, nativeFieldFoldInit, ite_true, residuePower]
    exact nativeBinaryOne_eq_residueBoolWord _
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    simp only [nativeFieldFoldStep, ite_true, nativeBinaryFieldMul_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord]), residuePower]

theorem residuePower_decode {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k)
    (hk : 0 < k) (hm : m.get (Fin.last k) = 1)
    (hb : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = k) (n : ℕ) :
    residueDecode m (residuePower m v n) = (residueDecode m v) ^ n := by
  induction n with
  | zero => rw [residuePower, residueOne_decode m hk, pow_zero]
  | succ n ih => rw [residuePower, residueMul_decode m _ _ hm hb hd, ih, pow_succ']

def nativePowers (p : PowerInput) : List (List Bool) :=
  (List.range (p.2 + 1)).map (fun n => nativePower (p.1, n))

theorem nativePowers_polytime :
    ComputableInPolyTime nativePowers powerEncoding (encList encBits) := by
  apply ComputableInPolyTime.mapWithInput
  · unfold powerEncoding
    fun_prop
  · apply nativePower_polytime.comp
    unfold powerEncoding
    fun_prop

theorem nativePowers_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (v : Vector (ZMod 2) k)
    (d : ℕ) :
    nativePowers (((k, residueBoolWord m), residueBoolWord v), d) =
      (List.ofFn (fun n : Fin (d + 1) => residuePower m v n.val)).map residueBoolWord := by
  apply List.ext_getElem (by simp [nativePowers])
  intro j h₁ h₂
  simp only [nativePowers, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact nativePower_exact m v j

def nativeEvalColumns (p : PowerInput) : List (List Bool) :=
  fieldMatrix (p.1.1, nativePowers p)

theorem nativeEvalColumns_polytime :
    ComputableInPolyTime nativeEvalColumns powerEncoding (encList encBits) := by
  apply fieldMatrix_polytime.comp
  have h₁ : ComputableInPolyTime (fun p : PowerInput => p.1.1) powerEncoding fieldPEncoding := by
    unfold powerEncoding
    fun_prop
  exact h₁.prod nativePowers_polytime

theorem nativeEvalColumns_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1))
    (v : Vector (ZMod 2) k) (d : ℕ) :
    nativeEvalColumns (((k, residueBoolWord m), residueBoolWord v), d) =
      (List.ofFn (fun n : Fin (d + 1) => residuePower m v n.val)).flatMap
        (fun w => List.ofFn (fun r => residueBoolWord (residueMul m (basisVector r) w))) := by
  exact (congrArg (fun L => fieldMatrix ((k, residueBoolWord m), L))
    (nativePowers_exact m v d)).trans (fieldMatrix_exact m _)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativePowers
