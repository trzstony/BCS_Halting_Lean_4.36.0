module

public import Papers.LowTotalDegree.TupleNativeRawCircuit
public import Papers.LowTotalDegree.TupleNativeDrawUniform
import Mathlib.Tactic

/-! The native accepting verifier starts from a uniform fixed-length tape.
The deterministic source gate-list program is an explicit interface. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram

abbrev NativeSeededLayout := ℕ × ((ℕ × ℕ) × List ℕ)

def nativeSeededLayoutEncoding : NativeSeededLayout ↪ List Bool :=
  encPair encUnary (encPair nativeEnumerationEncoding (encList encUnary))

abbrev NativeSeededInput := NativeSeededLayout × (List Bool × (List Bool × List Bool))

def nativeSeededEncoding : NativeSeededInput ↪ List Bool :=
  encPair nativeSeededLayoutEncoding (encPair encBits (encPair encBits encBits))

def nativeSeededDrawInput (p : NativeSeededInput) : NativeDrawSeedInput :=
  let k := p.1.1
  let n := p.1.2.1.1
  let s := p.1.2.1.2
  let h := n+s
  ((k,h,fieldExponent h s),p.2.1)

theorem nativeSeededDrawInput_polytime :
    ComputableInPolyTime nativeSeededDrawInput nativeSeededEncoding nativeDrawSeedEncoding := by
  have hk : ComputableInPolyTime (fun p : NativeSeededInput => p.1.1)
      nativeSeededEncoding encUnary := by
    unfold nativeSeededEncoding nativeSeededLayoutEncoding
    fun_prop
  have hs : ComputableInPolyTime (fun p : NativeSeededInput => p.1.2.1.2)
      nativeSeededEncoding encUnary := by
    unfold nativeSeededEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
    fun_prop
  have hn : ComputableInPolyTime (fun p : NativeSeededInput => p.1.2.1.1)
      nativeSeededEncoding encUnary := by
    unfold nativeSeededEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
    fun_prop
  have hh := ComputableInPolyTime.unary_add' hn hs
  have he := nativeFieldExponent_polytime.comp (hh.prod hs)
  have hw : ComputableInPolyTime (fun p : NativeSeededInput => p.2.1)
      nativeSeededEncoding encBits := by unfold nativeSeededEncoding; fun_prop
  exact (hk.prod (hh.prod he)).prod hw

def nativeSeededSuppliedInput (gen : List Bool → List NativeRawClauseGate)
    (p : NativeSeededInput × NativeSampledDraw) : NativeSuppliedVerifierInput :=
  let n := p.1.1.2.1.1
  let s := p.1.1.2.1.2
  let C := nativeLowerRawCircuit (p.1.1.2,gen p.2.1)
  (((n+s,s),p.1.2.2),C,p.2.2)

theorem nativeSeededSuppliedInput_polytime {gen : List Bool → List NativeRawClauseGate}
    (hgen : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding)) :
    ComputableInPolyTime (nativeSeededSuppliedInput gen)
      (encPair nativeSeededEncoding nativeSampledDrawEncoding) nativeSuppliedVerifierEncoding := by
  let enc := encPair nativeSeededEncoding nativeSampledDrawEncoding
  have hp : ComputableInPolyTime (fun p : NativeSeededInput × NativeSampledDraw => p.1.1.2)
      enc (encPair nativeEnumerationEncoding (encList encUnary)) := by
    unfold enc nativeSeededEncoding nativeSeededLayoutEncoding
    fun_prop
  have hu : ComputableInPolyTime (fun p : NativeSeededInput × NativeSampledDraw => p.2.1)
      enc encBits := by unfold enc nativeSampledDrawEncoding; fun_prop
  have hc := nativeLowerRawCircuit_polytime.comp (hp.prod (hgen.comp hu))
  have hdraw : ComputableInPolyTime (fun p : NativeSeededInput × NativeSampledDraw => p.2.2)
      enc (encPair encUnary (encPair (encList encBits) (encList encBits))) := by
    unfold enc nativeSampledDrawEncoding
    fun_prop
  have hr : ComputableInPolyTime (fun p : NativeSeededInput × NativeSampledDraw =>
      ((p.1.1.2.1.1 + p.1.1.2.1.2,p.1.1.2.1.2),p.1.2.2))
      enc nativeReplyInputEncoding := by
    unfold enc nativeSeededEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
      nativeReplyInputEncoding
    fun_prop
  exact hr.prod (hc.prod hdraw)

def nativeSeededVerifier (gen : List Bool → List NativeRawClauseGate)
    (p : NativeSeededInput) : Bool :=
  (nativeParseDrawSeed (nativeSeededDrawInput p)).elim false (fun d =>
    nativeSuppliedVerifier (nativeSeededSuppliedInput gen (p,d)))

theorem nativeSeededVerifier_polytime {gen : List Bool → List NativeRawClauseGate}
    (hgen : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding)) :
    ComputableInPolyTime (nativeSeededVerifier gen) nativeSeededEncoding encBool :=
  (nativeParseDrawSeed_polytime.comp nativeSeededDrawInput_polytime).optionElimWithInput
    (body := fun p d => nativeSuppliedVerifier (nativeSeededSuppliedInput gen (p,d)))
    (ComputableInPolyTime.const false)
    (nativeSuppliedVerifier_polytime.comp (nativeSeededSuppliedInput_polytime hgen))

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "N" => clauseInputCount m
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "L" => canonicalFiveLayout m s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)

structure NativeClauseProgram (W : BinaryDrawSource m s k X Y) where
  gen : List Bool → List NativeRawClauseGate
  time : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding)
  circuit_exact (u : BinaryWord (Fin k)) :
    nativeLowerRawCircuit (((N,s),List.ofFn (fun i => ((L).literal i).val)),
      gen (nativeBoolPacket (List.ofFn u))) =
      nativeTypedIdentityCircuit (m := m) (s := s) (W.circuit u).1

/-- Typed raw topological source circuits bridge to the native program API.
A counted source callback alone does not provide the native time hypothesis. -/
def nativeClauseProgram_of_raw (W : BinaryDrawSource m s k X Y)
    (hs : 0 < s) (gs : BinaryWord (Fin k) → List RawClauseGate)
    (gen : List Bool → List NativeRawClauseGate)
    (hgen : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding))
    (hraw : ∀ u, gen (nativeBoolPacket (List.ofFn u)) = (gs u).map nativeRawClauseGateCode)
    (hW : ∀ u, (W.circuit u).1 = ((RawClauseGate.compile (gs u) N s hs).toCheck
      (by unfold clauseInputCount; omega))) :
    NativeClauseProgram W where
  gen := gen
  time := hgen
  circuit_exact u := by
    rw [hraw u,hW u]
    exact nativeLowerRawCircuit_typed (gs u) hs (by unfold clauseInputCount; omega)

/-- Source validity is scoped to the exact fixed-width seed domain. The
native program is total, but it is not asked to describe circuits on other
seed widths. Every actual output respects the public padded gate bound. -/
structure NativeValidClauseProgram (W : BinaryDrawSource m s k X Y)
    extends NativeClauseProgram W where
  validSource (u : BinaryWord (Fin k)) :
    ∃ gs : List RawClauseGate,
      0 < gs.length ∧ gs.length ≤ s ∧ RawClauseGate.ValidList gs N ∧
        gen (nativeBoolPacket (List.ofFn u)) = gs.map nativeRawClauseGateCode

def nativeValidClauseProgram_of_raw (W : BinaryDrawSource m s k X Y)
    (hs : 0 < s) (gs : BinaryWord (Fin k) → List RawClauseGate)
    (gen : List Bool → List NativeRawClauseGate)
    (hgen : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding))
    (hraw : ∀ u, gen (nativeBoolPacket (List.ofFn u)) = (gs u).map nativeRawClauseGateCode)
    (hg : ∀ u, 0 < (gs u).length ∧ (gs u).length ≤ s ∧ RawClauseGate.ValidList (gs u) N)
    (hW : ∀ u, (W.circuit u).1 = ((RawClauseGate.compile (gs u) N s hs).toCheck
      (by unfold clauseInputCount; omega))) :
    NativeValidClauseProgram W where
  toNativeClauseProgram := nativeClauseProgram_of_raw W hs gs gen hgen hraw hW
  validSource u := ⟨gs u,(hg u).1,(hg u).2.1,(hg u).2.2,hraw u⟩

theorem nativeSeededVerifier_actual (W : BinaryDrawSource m s k X Y)
    (P : NativeClauseProgram W) (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus) (w : Seed) (alice bob : List (ZMod 2)) :
    nativeSeededVerifier P.gen ((k,((N,s),List.ofFn (fun i => ((L).literal i).val))),
      ((nativeUniformSeedEquiv k h E) w).val,nativeBoolPacket alice,nativeBoolPacket bob) =
      chargedBinaryAcceptOnPackets W w alice bob := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra (BinaryVerifierSymbol h s) 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
  unfold nativeSeededVerifier
  change (nativeParseDrawSeed ((k,h,E),((nativeUniformSeedEquiv k h E) w).val)).elim false _ = _
  rw [nativeParseDrawSeed_actual modulus hm]
  unfold nativeSeededSuppliedInput nativeTypedDrawResult
  simp only [Option.elim_some]
  change nativeSuppliedVerifier (((h,s),nativeBoolPacket alice,nativeBoolPacket bob),
    nativeLowerRawCircuit (((N,s),List.ofFn (fun i => ((L).literal i).val)),
      P.gen (nativeBoolPacket (List.ofFn q.1))),q.2.2.2.val,
      List.ofFn (fun j => residueBoolWord (q.2.1 j)),
      List.ofFn (fun j => residueBoolWord (q.2.2.1 j))) = _
  rw [P.circuit_exact]
  exact nativeSuppliedVerifier_actual W w modulus hm alice bob

end Papers.LowTotalDegree.Tuple
