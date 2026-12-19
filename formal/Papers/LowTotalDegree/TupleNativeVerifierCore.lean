module

public import Papers.LowTotalDegree.TupleNativeFactoredIdentityExact
public import Papers.LowTotalDegree.TupleNativeWireComparison
public import Papers.LowTotalDegree.TupleNativeWireFrontEnd
import Mathlib.Tactic

/-! Compose the complete native verifier decision at fixed, supplied sample
registers and a supplied, serialized circuit. This is the counted
Boolean arithmetic core, not a certificate for generating the source circuit. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Circuit, experiment tag, checked point, raw direction. -/
abbrev NativeDrawRegisters :=
  NativeIdentityCircuit × (ℕ × (List (List Bool) × List (List Bool)))

def nativeDrawRegistersEncoding : NativeDrawRegisters ↪ List Bool :=
  encPair nativeIdentityCircuitEncoding
    (encPair encUnary (encPair (encList encBits) (encList encBits)))

abbrev NativeGivenCoreInput := NativePacketCore × NativeDrawRegisters

def nativeGivenCoreEncoding : NativeGivenCoreInput ↪ List Bool :=
  encPair nativePacketCoreEncoding nativeDrawRegistersEncoding

def nativeGivenCoreIdentityInput (p : NativeGivenCoreInput) : NativeIdentityInput :=
  ((p.1.1.2,p.1.2.1),p.2.1,p.2.2.2.1,p.1.2.2.2)

def nativeGivenCoreComparisonInput (p : NativeGivenCoreInput) : NativeComparisonInput :=
  ((p.2.2.1,p.1.2.2.1.1),((p.1.1,p.1.2.1,p.2.2.2.1,p.2.2.2.2),p.1.2.2.1.2,p.1.2.2.2))

def nativeGivenCore (p : NativeGivenCoreInput) : Bool :=
  nativeIdentityCheck (nativeGivenCoreIdentityInput p) &&
    nativeComparison (nativeGivenCoreComparisonInput p)

theorem nativeGivenCore_polytime :
    ComputableInPolyTime nativeGivenCore nativeGivenCoreEncoding encBool := by
  have hi : ComputableInPolyTime nativeGivenCoreIdentityInput nativeGivenCoreEncoding
      nativeIdentityEncoding := by
    unfold nativeGivenCoreIdentityInput nativeGivenCoreEncoding nativePacketCoreEncoding
      nativeEnumerationEncoding nativeDecodedRepliesEncoding nativeDrawRegistersEncoding
      nativeIdentityEncoding nativeFieldParamsEncoding
    fun_prop
  have hc : ComputableInPolyTime nativeGivenCoreComparisonInput nativeGivenCoreEncoding
      nativeComparisonEncoding := by
    unfold nativeGivenCoreComparisonInput nativeGivenCoreEncoding nativePacketCoreEncoding
      nativeEnumerationEncoding nativeDecodedRepliesEncoding nativeAliceRowsEncoding
      nativeDrawRegistersEncoding nativeComparisonEncoding nativeLineCheckEncoding
      nativeLineScalarEncoding
    fun_prop
  exact (nativeIdentityCheck_polytime.comp hi).bool_and' (nativeComparison_polytime.comp hc)

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin h → Bits
local notation "Reply" => FiveAnswer Bits h (4 * h)

def nativeTypedDrawRegisters (G : CircuitCheck (Fin h) s)
    (z v : Pt) (t : Fin 8) : NativeDrawRegisters :=
  (nativeTypedIdentityCircuit (m := m) (s := s) G,t.val,
    List.ofFn (fun j => residueBoolWord (z j)),List.ofFn (fun j => residueBoolWord (v j)))

theorem nativeGivenCore_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) s) (z v : Pt) (t : Fin 8) (a : Reply) (b : AnswerIndex h → Bits) :
    nativeGivenCore (((h,E),residueBoolWord modulus,nativeTypedAliceRows a,nativeTypedBobRows b),
      nativeTypedDrawRegisters G z v t) =
      (searchedVerifierCoreCharged (fun _ : Unit => G) modulus hm () z v t a b).1 := by
  unfold nativeGivenCore searchedVerifierCoreCharged chargedFiveCore
  let _ := searchedExecutableBinaryField h s modulus hm
  change (nativeIdentityCheck (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) &&
    nativeComparison ((t.val,(nativeTypedAliceRows (m := m) (s := s) a).1),
      (((h,E),residueBoolWord modulus,List.ofFn (fun i => residueBoolWord (z i)),
        List.ofFn (fun i => residueBoolWord (v i))),
        (nativeTypedAliceRows (m := m) (s := s) a).2,nativeTypedBobRows (m := m) (s := s) b))) = _
  rw [nativeIdentityCheck_counted modulus hm, nativeComparison_counted modulus hm]

end Papers.LowTotalDegree.Tuple
