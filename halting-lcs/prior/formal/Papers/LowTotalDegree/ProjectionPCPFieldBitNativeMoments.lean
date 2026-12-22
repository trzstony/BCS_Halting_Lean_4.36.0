module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativePowers
public import Papers.LowTotalDegree.ProjectionPCPFieldCurves
import Mathlib.Tactic

/-! Native Frobenius moments, computed by repeated squaring so neither
binary exponentiation expansion nor quadratically large field tables
are needed on malformed inputs. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMoments

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple Polynomial
open ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativePowers

def squareStep (p : FieldP) (w : List Bool) : List Bool :=
  (nativeBinaryFieldMul (p.2, w, w)).take p.1

theorem squareStep_polytime :
    ComputableInPolyTime (fun p : FieldP × List Bool => squareStep p.1 p.2)
      (encPair fieldPEncoding encBits) encBits := by
  unfold squareStep
  apply ComputableInPolyTime.bitsTakeWithInput
  · apply nativeBinaryFieldMul_polytime.comp
    unfold fieldPEncoding nativeMulEncoding
    fun_prop
  · unfold fieldPEncoding
    fun_prop

def nativeFrob (p : PowerInput) : List Bool :=
  (squareStep p.1.1)^[p.2] (p.1.2.take p.1.1.1)

theorem nativeFrob_polytime :
    ComputableInPolyTime nativeFrob powerEncoding encBits := by
  have hp : ComputableInPolyTime (fun p : PowerInput => p.1.1) powerEncoding fieldPEncoding := by
    unfold powerEncoding
    fun_prop
  have hk : ComputableInPolyTime (fun p : PowerInput => p.1.1.1) powerEncoding encUnary := by
    unfold powerEncoding fieldPEncoding
    fun_prop
  have hr : ComputableInPolyTime (fun p : PowerInput => p.1.2) powerEncoding encBits := by
    unfold powerEncoding
    fun_prop
  have hb : PolyBounded (fun p : PowerInput => (powerEncoding p).length) (fun p => p.1.1.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hk.polyBounded_length
  refine ComputableInPolyTime.iterateWith hp (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.bitsTakeWithInput hr hk) squareStep_polytime hb ?_
  intro p i _
  simp only [encBits_apply]
  cases i with
  | zero => simp
  | succ i => simp [Function.iterate_succ_apply', squareStep]

local notation "Bit" => ZMod 2

def residueFrob {k : ℕ} (m : Vector Bit (k + 1)) (v : Vector Bit k) (i : ℕ) : Vector Bit k :=
  (fun w => residueMul m w w)^[i] v

theorem nativeFrob_exact {k : ℕ} (m : Vector Bit (k + 1)) (v : Vector Bit k) (i : ℕ) :
    nativeFrob (((k, residueBoolWord m), residueBoolWord v), i) =
      residueBoolWord (residueFrob m v i) := by
  unfold nativeFrob residueFrob
  rw [List.take_of_length_le (by simp [residueBoolWord])]
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih, squareStep, nativeBinaryFieldMul_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord])]

theorem residueFrob_decode {k : ℕ} (m : Vector Bit (k + 1)) (v : Vector Bit k)
    (hLead : m.get (Fin.last k) = 1) (hm : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = k) (i : ℕ) :
    residueDecode m (residueFrob m v i) = (residueDecode m v) ^ (2 ^ i) := by
  unfold residueFrob
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', residueMul_decode m _ _ hLead hm hd, ih, pow_succ, pow_mul,
      pow_two]

def nativeMoments (p : PowerInput) : List (List Bool) :=
  (List.range p.2).map (fun i => nativeFrob (p.1, i))

theorem nativeMoments_polytime :
    ComputableInPolyTime nativeMoments powerEncoding (encList encBits) := by
  unfold nativeMoments
  apply ComputableInPolyTime.mapWithInput
  · unfold powerEncoding
    fun_prop
  · apply nativeFrob_polytime.comp
    unfold powerEncoding
    fun_prop

theorem nativeMoments_exact {k : ℕ} (m : Vector Bit (k + 1)) (v : Vector Bit k) (s : ℕ) :
    nativeMoments (((k, residueBoolWord m), residueBoolWord v), s) =
      List.ofFn (fun i : Fin s => residueBoolWord (residueFrob m v i.val)) := by
  apply List.ext_getElem (by simp [nativeMoments])
  intro j hj hj'
  simp only [nativeMoments, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact nativeFrob_exact m v j

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMoments
