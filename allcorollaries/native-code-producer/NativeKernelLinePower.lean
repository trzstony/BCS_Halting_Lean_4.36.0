import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns
import Papers.LowTotalDegree.TupleNativeBinaryInverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! The native power table needed by the kernel line readout. This
depends only on the bit arithmetic, not a different verifier's sampler. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeKernelLinePower

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeColumns

abbrev PowerInput := (FieldP × List Bool) × ℕ

def powerEncoding : PowerInput ↪ List Bool := encPair (encPair fieldPEncoding encBits) encUnary

def powerStep (p : FieldP × List Bool) (acc : List Bool) (_ : Bool) : List Bool :=
  (nativeBinaryFieldMul (p.1.2,p.2,acc)).take p.1.1

def nativePower (p : PowerInput) : List Bool :=
  (List.replicate p.2 true).foldl (powerStep p.1) (nativeBinaryOne p.1.1.1)

private theorem power_length (p : FieldP × List Bool) (l : List Bool) (acc : List Bool)
    (h : acc.length ≤ p.1.1) : (l.foldl (powerStep p) acc).length ≤ p.1.1 := by
  induction l generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp [powerStep]

theorem nativePower_polytime : ComputableInPolyTime nativePower powerEncoding encBits := by
  let ep := encPair fieldPEncoding encBits
  have hp := fst ep encUnary
  have hw := hp.fst'.fst'
  have hr : ComputableInPolyTime (fun p : PowerInput => List.replicate p.2 true)
      powerEncoding (encList encBool) := bitsToList.comp ((bitsReplicate true).comp (snd ep encUnary))
  let outer := fst (encPair ep encBits) encBool
  let prm := outer.fst'
  let acc := outer.snd'
  have hstep : ComputableInPolyTime (fun p : ((FieldP × List Bool) × List Bool) × Bool =>
      powerStep p.1.1 p.1.2 p.2) (encPair (encPair ep encBits) encBool) encBits := by
    exact bitsTakeWithInput (nativeBinaryFieldMul_polytime.comp
      (prm.fst'.snd'.prod (prm.snd'.prod acc))) prm.fst'.fst'
  have hb : PolyBounded (fun p : PowerInput => ((encPair ep encUnary) p).length) (fun p => p.1.1.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hw.polyBounded_length
  exact foldlWith (step := powerStep) hp hr (nativeBinaryOne_polytime.comp hw) hstep hb
    (fun p i _ => by
      simp only [encBits_apply]
      apply power_length
      simp [nativeBinaryOne])

def residuePower {k : ℕ} (m : Vector (ZMod 2) (k+1)) (v : Vector (ZMod 2) k) :
    ℕ → Vector (ZMod 2) k
  | 0 => residueOne (ZMod 2) k
  | n+1 => residueMul m v (residuePower m v n)

theorem nativePower_exact {k : ℕ} (m : Vector (ZMod 2) (k+1)) (v : Vector (ZMod 2) k) (j : ℕ) :
    nativePower (((k,residueBoolWord m),residueBoolWord v),j) =
      residueBoolWord (residuePower m v j) := by
  induction j with
  | zero => exact nativeBinaryOne_eq_residueBoolWord k
  | succ j ih =>
    change (List.replicate (j+1) true).foldl (powerStep ((k,residueBoolWord m),residueBoolWord v))
      (nativeBinaryOne k) = _
    rw [List.replicate_succ', List.foldl_append]
    change powerStep ((k,residueBoolWord m),residueBoolWord v)
      (nativePower (((k,residueBoolWord m),residueBoolWord v),j)) true = _
    rw [ih]
    simp only [powerStep, nativeBinaryFieldMul_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord]), residuePower]

theorem residuePower_decode {k : ℕ} (m : Vector (ZMod 2) (k+1)) (v : Vector (ZMod 2) k)
    (hk : 0 < k) (hLead : m.get (Fin.last k) = 1) (hm : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = k) (j : ℕ) :
    residueDecode m (residuePower m v j) = (residueDecode m v)^j := by
  induction j with
  | zero => rw [residuePower, residueOne_decode m hk, pow_zero]
  | succ j ih => rw [residuePower, residueMul_decode m _ _ hLead hm hd, ih, pow_succ']

def nativePowers (p : PowerInput) : List (List Bool) :=
  (List.range (p.2+1)).map (fun j => nativePower (p.1,j))

theorem nativePowers_polytime : ComputableInPolyTime nativePowers powerEncoding (encList encBits) := by
  let ep := encPair fieldPEncoding encBits
  have hp := fst ep encUnary
  have hj := snd ep encUnary
  have ha := fst powerEncoding encUnary
  have hb := snd powerEncoding encUnary
  exact mapWithInput (unary_range' (unary_add' hj (const 1)))
    (nativePower_polytime.comp ((hp.comp ha).prod hb))

theorem nativePowers_exact {k : ℕ} (m : Vector (ZMod 2) (k+1)) (v : Vector (ZMod 2) k) (d : ℕ) :
    nativePowers (((k,residueBoolWord m),residueBoolWord v),d) =
      (List.ofFn (fun j : Fin (d+1) => residuePower m v j.val)).map residueBoolWord := by
  apply List.ext_getElem (by simp [nativePowers])
  intro j h₁ h₂
  simp only [nativePowers, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact nativePower_exact m v j

def nativeEvalColumns (p : PowerInput) : List (List Bool) := fieldMatrix (p.1.1,nativePowers p)

theorem nativeEvalColumns_polytime : ComputableInPolyTime nativeEvalColumns powerEncoding (encList encBits) :=
  fieldMatrix_polytime.comp (((fst (encPair fieldPEncoding encBits) encUnary).fst').prod nativePowers_polytime)

theorem nativeEvalColumns_exact {k : ℕ} (m : Vector (ZMod 2) (k+1)) (v : Vector (ZMod 2) k) (d : ℕ) :
    nativeEvalColumns (((k,residueBoolWord m),residueBoolWord v),d) =
      (List.ofFn (fun j : Fin (d+1) => residuePower m v j.val)).flatMap
        (fun w => List.ofFn (fun i => residueBoolWord (residueMul m (basisVector i) w))) := by
  unfold nativeEvalColumns
  rw [nativePowers_exact, fieldMatrix_exact]

end HaltingLCS.NativeKernelLinePower

#print axioms HaltingLCS.NativeKernelLinePower.nativeEvalColumns_polytime
#print axioms HaltingLCS.NativeKernelLinePower.nativeEvalColumns_exact
