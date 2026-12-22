module

public import Papers.LowTotalDegree.TupleNativeBinaryConvolution
import Mathlib.Tactic

/-! A native polynomial-time implementation of the counted, descending monic
remainder loop. Every intermediate materialized word has the same width. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Divisor degree, remaining positions, divisor coefficients, dividend coefficients. -/
abbrev NativeReductionState := (ℕ × ℕ) × (List Bool × List Bool)

def nativeReductionEncoding : NativeReductionState ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encBits encBits)

/-- Cancel exactly the indicated high coefficient in the same padded buffer. -/
def nativeBinaryCancel (p : NativeReductionState) : List Bool :=
  let e := p.1.1
  let t := p.1.2
  let b := p.2.1
  let v := p.2.2
  (List.range v.length).map fun i =>
    Bool.xor (v.getD i false)
      (if t ≤ i then v.getD (e + t) false && b.getD (i - t) false else false)

@[simp] theorem nativeBinaryCancel_length (p : NativeReductionState) :
    (nativeBinaryCancel p).length = p.2.2.length := by simp [nativeBinaryCancel]

theorem nativeBinaryCancel_polytime :
    ComputableInPolyTime nativeBinaryCancel nativeReductionEncoding encBits := by
  unfold nativeBinaryCancel nativeReductionEncoding
  dsimp only
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · fun_prop

/-- Decrement the high position before taking its actual cancellation step. -/
def nativeBinaryReductionStep (p : NativeReductionState) : NativeReductionState :=
  let t := p.1.2 - 1
  ((p.1.1,t),(p.2.1,nativeBinaryCancel ((p.1.1,t),p.2)))

theorem nativeBinaryReductionStep_polytime :
    ComputableInPolyTime nativeBinaryReductionStep
      nativeReductionEncoding nativeReductionEncoding := by
  unfold nativeBinaryReductionStep
  dsimp only
  have hpre : ComputableInPolyTime (fun p : NativeReductionState =>
      ((p.1.1,p.1.2 - 1),p.2)) nativeReductionEncoding nativeReductionEncoding := by
    unfold nativeReductionEncoding
    fun_prop
  have hlast := nativeBinaryCancel_polytime.comp hpre
  have hmid : ComputableInPolyTime (fun p : NativeReductionState => p.2.1)
      nativeReductionEncoding encBits := by
    unfold nativeReductionEncoding
    fun_prop
  exact ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp
    hpre).prod (hmid.prod hlast)

theorem nativeBinaryReductionStep_length_le (p : NativeReductionState) :
    (nativeReductionEncoding (nativeBinaryReductionStep p)).length ≤
      (nativeReductionEncoding p).length := by
  simp only [nativeReductionEncoding, nativeBinaryReductionStep, length_encPair,
    encBits_apply, encUnary_apply, List.length_replicate, nativeBinaryCancel_length]
  have ht := Nat.sub_le p.1.2 1
  omega

/-- The loop counter is part of the unary input, and every intermediate
buffer is bounded by its original encoded width. -/
def nativeBinaryReduction (p : NativeReductionState) : List Bool :=
  (nativeBinaryReductionStep^[p.1.2] p).2.2

theorem nativeBinaryReduction_polytime :
    ComputableInPolyTime nativeBinaryReduction nativeReductionEncoding encBits := by
  have hc : ComputableInPolyTime (fun p : NativeReductionState => p.1.2)
      nativeReductionEncoding encUnary := by unfold nativeReductionEncoding; fun_prop
  have hloop := ComputableInPolyTime.iterate_of_bounded_growth hc
    (ComputableInPolyTime.id' (encIn := nativeReductionEncoding)) nativeBinaryReductionStep_polytime
    (growth := 0) (fun p => by
      simpa only [Nat.add_zero] using nativeBinaryReductionStep_length_le p)
  have hp : ComputableInPolyTime (fun p : NativeReductionState => p.2.2)
      nativeReductionEncoding encBits := by unfold nativeReductionEncoding; fun_prop
  exact hp.comp hloop

private theorem nativeFieldBit_sub (a b : ZMod 2) :
    nativeFieldBit (a - b) = Bool.xor (nativeFieldBit a) (nativeFieldBit b) := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, nativeFieldBit_add]

/-- The exact wire-cancellation step, coordinate for coordinate. -/
theorem nativeBinaryCancel_exact {e k : ℕ} (b : Vector (ZMod 2) (e + 1))
    (t : ℕ) (ht : e + t < k + 1) (v : Vector (ZMod 2) (k + 1)) :
    nativeBinaryCancel ((e,t),(residueBoolWord b,residueBoolWord v)) =
      residueBoolWord (Vector.ofFn (wireCancel b.get t ht v.get)) := by
  apply List.ext_getElem (by simp [residueBoolWord])
  intro i hi hi'
  have hi₀ : i < k + 1 := by simpa [residueBoolWord] using hi
  have hRight : (residueBoolWord (Vector.ofFn (wireCancel b.get t ht v.get)))[i]'hi' =
      nativeFieldBit ((Vector.ofFn (wireCancel b.get t ht v.get)).get ⟨i,hi₀⟩) := by
    simp only [residueBoolWord, List.getElem_ofFn]
    rfl
  rw [hRight]
  simp only [nativeBinaryCancel, List.getElem_map, List.getElem_range]
  change Bool.xor ((residueBoolWord v).getD i false)
    (if t ≤ i then (residueBoolWord v).getD (e + t) false &&
      (residueBoolWord b).getD (i-t) false else false) =
      nativeFieldBit ((Vector.ofFn (wireCancel b.get t ht v.get)).get ⟨i,hi₀⟩)
  have hv : (Vector.ofFn (wireCancel b.get t ht v.get)).get ⟨i,hi₀⟩ =
      wireCancel b.get t ht v.get ⟨i,hi₀⟩ := Vector.getElem_ofFn hi₀
  rw [hv, wireCancel, nativeFieldBit_sub, residueBoolWord_getD]
  simp only [residueCoeff, dite_eq_left hi₀]
  congr 1
  by_cases hit : t ≤ i
  · simp only [hit, ite_true, residueBoolWord_getD, ← nativeFieldBit_mul]
    simp [residueCoeff, wireCoeff, ht]
  · simp [hit, nativeFieldBit]

/-- Exact descending elimination, retaining all padded coefficients. -/
theorem nativeBinaryReduction_exact {e k : ℕ} (b : Vector (ZMod 2) (e + 1))
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Vector (ZMod 2) (k + 1)) :
    nativeBinaryReduction ((e,t),(residueBoolWord b,residueBoolWord v)) =
      residueBoolWord (vectorRemainderLoop b.get t ht v) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    unfold nativeBinaryReduction
    rw [Function.iterate_succ_apply]
    change (nativeBinaryReductionStep^[t]
      ((e,t),(residueBoolWord b,nativeBinaryCancel
        ((e,t),(residueBoolWord b,residueBoolWord v))))).2.2 = _
    rw [nativeBinaryCancel_exact b t (by omega : e + t < k + 1) v]
    exact ih (by omega) _

/-- The original counted loop, not a merely algebraically equivalent division. -/
theorem nativeBinaryReduction_counted {e k : ℕ} (b : Vector (ZMod 2) (e + 1))
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Vector (ZMod 2) (k + 1)) :
    nativeBinaryReduction ((e,t),(residueBoolWord b,residueBoolWord v)) =
      residueBoolWord (countedRemainderLoop b.get t ht v).1 := by
  rw [(countedRemainderLoop_exact b.get t ht v).1]
  exact nativeBinaryReduction_exact b t ht v

end Papers.LowTotalDegree.Tuple
