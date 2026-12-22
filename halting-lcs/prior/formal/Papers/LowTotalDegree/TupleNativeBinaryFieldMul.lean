module

public import Papers.LowTotalDegree.TupleNativeBinaryReduction
import Mathlib.Tactic

/-! The verifier's counted field multiplication implemented by one uniform
native polynomial-time function on the three actual flat words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeMulInput := List Bool × (List Bool × List Bool)

def nativeMulEncoding : NativeMulInput ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- With equal-width operands, convolve into the original padded array,
cancel exactly the original high positions, and return the low coefficients. -/
def nativeBinaryFieldMul (p : NativeMulInput) : List Bool :=
  let e := p.2.1.length
  let con := nativeBinaryConvolution p.2
  (nativeBinaryReduction ((e,e+1),(p.1,con))).take e

/-- A native time certificate uniform in the coefficient width, modulus,
and both operands. This is not a lookup table selected per field. -/
theorem nativeBinaryFieldMul_polytime :
    ComputableInPolyTime nativeBinaryFieldMul nativeMulEncoding encBits := by
  have hwords : ComputableInPolyTime (fun p : NativeMulInput => p.2)
      nativeMulEncoding (encPair encBits encBits) := by
    unfold nativeMulEncoding
    fun_prop
  have hmod : ComputableInPolyTime (fun p : NativeMulInput => p.1)
      nativeMulEncoding encBits := by unfold nativeMulEncoding; fun_prop
  have he : ComputableInPolyTime (fun p : NativeMulInput => p.2.1.length)
      nativeMulEncoding encUnary := by unfold nativeMulEncoding; fun_prop
  have ht : ComputableInPolyTime (fun p : NativeMulInput => p.2.1.length + 1)
      nativeMulEncoding encUnary := by unfold nativeMulEncoding; fun_prop
  have hcon := nativeBinaryConvolution_polytime.comp hwords
  have hinput : ComputableInPolyTime (fun p : NativeMulInput =>
      ((p.2.1.length,p.2.1.length + 1),(p.1,nativeBinaryConvolution p.2)))
      nativeMulEncoding nativeReductionEncoding :=
    (he.prod ht).prod (hmod.prod hcon)
  exact ComputableInPolyTime.bitsTakeWithInput (nativeBinaryReduction_polytime.comp hinput) he

/-- Only the high padding is discarded from the verifier's fixed array. -/
theorem residueBoolWord_truncate {e : ℕ} (v : Vector (ZMod 2) (2 * e + 1)) :
    (residueBoolWord v).take e = residueBoolWord (residueTruncate v) := by
  apply List.ext_getElem (by simp [residueBoolWord]; omega)
  intro j hj hj'
  have he : j < e := by simpa [residueBoolWord] using hj'
  have hk : j < 2 * e + 1 := by omega
  simp only [List.getElem_take, residueBoolWord, List.getElem_ofFn]
  change decide (v.get ⟨j,hk⟩ = 1) = decide ((residueTruncate v).get ⟨j,he⟩ = 1)
  have hv : (residueTruncate v).get ⟨j,he⟩ = v.get ⟨j,hk⟩ := by
    unfold residueTruncate
    exact Vector.getElem_ofFn he
  rw [hv]

/-- Exact equality to the output of the counted field multiplier, for the
actual operand and modulus coefficient order. No algebraic convention bridge
or replacement modulus is required. -/
theorem nativeBinaryFieldMul_counted {e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    nativeBinaryFieldMul (residueBoolWord modulus,residueBoolWord a,residueBoolWord b) =
      residueBoolWord (chargedResidueMul modulus a b).1 := by
  rw [chargedResidueMul_exact]
  unfold nativeBinaryFieldMul
  have he : (residueBoolWord a).length = e := by simp [residueBoolWord]
  dsimp only
  rw [he, nativeBinaryConvolution_exact,
    nativeBinaryReduction_exact modulus (e + 1) (by omega : e + (e + 1) ≤ 2 * e + 1),
    residueBoolWord_truncate]
  unfold residueMul vectorRemainder
  have hloop {r t : ℕ} (h : r = t) (hr : e + r ≤ 2 * e + 1) (ht : e + t ≤ 2 * e + 1) :
      vectorRemainderLoop modulus.get r hr (residueConvolution a b) =
        vectorRemainderLoop modulus.get t ht (residueConvolution a b) := by
    subst t
    rfl
  apply congrArg (fun v : Vector (ZMod 2) (2 * e + 1) => residueBoolWord (residueTruncate v))
  exact hloop (r := e + 1) (t := 2 * e + 1 - e) (by omega) (by omega) (by omega)

/-- The verified field operation on coefficient vectors has the same
representation at the output tape of the native implementation. -/
theorem nativeBinaryFieldMul_exact {e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    nativeBinaryFieldMul (residueBoolWord modulus,residueBoolWord a,residueBoolWord b) =
      residueBoolWord (residueMul modulus a b) := by
  rw [nativeBinaryFieldMul_counted, chargedResidueMul_exact]

/-- This is also the exact output of the multiplication node in the
counted field-expression verifier. -/
theorem nativeBinaryFieldMul_countedExpr {e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    nativeBinaryFieldMul (residueBoolWord modulus,residueBoolWord a,residueBoolWord b) =
      residueBoolWord (chargedFieldExpr modulus (.mul (.input a) (.input b))).1 :=
  nativeBinaryFieldMul_counted modulus a b

end Papers.LowTotalDegree.Tuple
