module

public import Papers.LowTotalDegree.TupleNativeBinaryInverse
public import Papers.LowTotalDegree.TupleBinaryExecutableField
import Mathlib.Tactic

/-! One native scalar factor of the Lagrange evaluation rule; the
field subtraction and inverse are the same checked residue machines. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLagrangeFactor

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple Polynomial

abbrev Input := (ℕ × List Bool) × (List Bool × List Bool × List Bool)

def inputEncoding : Input ↪ List Bool :=
  encPair (encPair encUnary encBits) (encPair encBits (encPair encBits encBits))

/-- The three operand words are the evaluation point, numerator basis
node and other node. A zero denominator has the field's usual zero fallback. -/
def nativeFactor (p : Input) : List Bool :=
  nativeBinaryFieldDiv (p.1.1, p.1.2, nativeResidueAddition (p.2.1, p.2.2.2),
    nativeResidueAddition (p.2.2.1, p.2.2.2))

theorem nativeFactor_polytime :
    ComputableInPolyTime nativeFactor inputEncoding encBits := by
  have hs : ComputableInPolyTime (fun p : Input => nativeResidueAddition (p.2.1, p.2.2.2))
      inputEncoding encBits := by
    unfold nativeResidueAddition inputEncoding
    apply ComputableInPolyTime.bitsZipWithInput Bool.xor <;> fun_prop
  have ht : ComputableInPolyTime (fun p : Input => nativeResidueAddition (p.2.2.1, p.2.2.2))
      inputEncoding encBits := by
    unfold nativeResidueAddition inputEncoding
    apply ComputableInPolyTime.bitsZipWithInput Bool.xor <;> fun_prop
  have hn : ComputableInPolyTime (fun p : Input => p.1.1) inputEncoding encUnary := by
    unfold inputEncoding
    fun_prop
  have hm : ComputableInPolyTime (fun p : Input => p.1.2) inputEncoding encBits := by
    unfold inputEncoding
    fun_prop
  exact nativeBinaryFieldDiv_polytime.comp (hn.prod (hm.prod (hs.prod ht)))

local notation "Bit" => ZMod 2

def residueFactor {k : ℕ} (m : Vector Bit (k + 1)) (u a b : Vector Bit k) : Vector Bit k :=
  residueDiv m (residueAdd u b) (residueAdd a b)

theorem nativeFactor_exact {h k : ℕ} (he : 2 ^ k ≤ nativeLayoutFieldBudget h)
    (m : Vector Bit (k + 1)) (u a b : Vector Bit k) :
    nativeFactor ((h, residueBoolWord m), residueBoolWord u, residueBoolWord a, residueBoolWord b)
      = residueBoolWord (residueFactor m u a b) := by
  simp only [nativeFactor, nativeResidueAddition_exact, nativeBinaryFieldDiv_counted he,
    chargedResidueDiv_exact, residueFactor]

theorem residueFactor_decode {k : ℕ} (m : Vector Bit (k + 1))
    [Fact (Irreducible (polynomialFromWire m.get))] (u a b : Vector Bit k) (hk : 0 < k)
    (hLead : m.get (Fin.last k) = 1) (hm : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = k) :
    residueDecode m (residueFactor m u a b) =
      (residueDecode m u - residueDecode m b) / (residueDecode m a - residueDecode m b) := by
  rw [residueFactor, residueDiv_decode m hk hLead hm hd, residueAdd_decode, residueAdd_decode]
  have hn : residueNeg b = b := by
    apply Vector.ext
    intro j hj
    simp [residueNeg, ZMod.neg_eq_self_mod_two]
    rfl
  have he : -residueDecode m b = residueDecode m b := by
    rw [← residueNeg_decode, hn]
  simp only [sub_eq_add_neg, he]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLagrangeFactor
