import NativeCodeScopedTags
import NativeCodeFourierTickets
import NativeCodeWeightedJoin
import NativeLiteralFiveCompiler
import NativeEmissionWeights
import NativeRootRegistry

set_option maxHeartbeats 520000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

/-! Native composition from the binary halting prefix and supplied exact
Section 3 packet tables to one joint weighted signed table. The remaining
packet-production step is deliberately an input, not an uncharged oracle. -/
namespace HaltingLCS.NativeCodeJoinedEmitter

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCodeScopedTags
open HaltingLCS.NativeBasisParametricFive (WireName)

abbrev Rows := NativeCodeWeightedJoin.Rows Name
abbrev RootLaws := NativeCodeWeightedJoin.RootLaws Name
abbrev Output := NativeCodeWeightedJoin.EncodedInput Name
abbrev ExtraRows := List NativeCodeExtras.WordTicket
abbrev FourierRows := List NativeCodeFourierTickets.Ticket

def encExtraRows : ExtraRows ↪ List Bool := encList NativeCodeExtras.encWordTicket
def encFourierRows : FourierRows ↪ List Bool := encList NativeCodeFourierTickets.encTicket
def encRows : Rows ↪ List Bool := NativeCodeWeightedJoin.encRows encName
def encOutput : Output ↪ List Bool := NativeCodeWeightedJoin.encOutput encName

def identifyRows (p : Catalogue × FourierRows) : ExtraRows :=
  p.2.map (fun t => (identifyWord (p.1,t.1),t.2))

theorem identifyRows_polytime : ComputableInPolyTime identifyRows
    (encPair encCatalogue encFourierRows) encExtraRows := by
  let ei := encPair encCatalogue encFourierRows
  let er := NativeCodeFourierTickets.encTicket
  have hh : ComputableInPolyTime (fun p : (Catalogue × FourierRows) × NativeCodeFourierTickets.Ticket =>
      identifyWord (p.1.1,p.2.1)) (encPair ei er) NativeCodeExtras.encWord :=
    identifyWord_polytime.comp ((fst ei er).fst'.prod (snd ei er).fst')
  exact mapWithInput (snd encCatalogue encFourierRows) (hh.prod (snd ei er).snd')

def scopeRows (p : ScopeData × ExtraRows) : Rows :=
  p.2.map (fun t => (scopeWord (p.1,t.1),t.2))

theorem scopeRows_polytime : ComputableInPolyTime scopeRows
    (encPair encScope encExtraRows) encRows := by
  let ei := encPair encScope encExtraRows
  let er := NativeCodeExtras.encWordTicket
  have hh : ComputableInPolyTime
      (fun p : (ScopeData × ExtraRows) × NativeCodeExtras.WordTicket => scopeWord (p.1.1,p.2.1))
      (encPair ei er) encWord :=
    scopeWord_polytime.comp ((fst ei er).fst'.prod (snd ei er).fst')
  exact mapWithInput (snd encScope encExtraRows) (hh.prod (snd ei er).snd')

abbrev RootPacket := ScopeData × Catalogue × NativeCodeExtras.Input × List NativeCodeFourierTickets.Packet

def encRootPacket : RootPacket ↪ List Bool :=
  encPair encScope (encPair encCatalogue
    (encPair NativeCodeExtras.encInput (encList NativeCodeFourierTickets.encPacket)))

def codeRows (p : RootPacket) : RootLaws :=
  (scopeRows (p.1,identifyRows (p.2.1,NativeCodeFourierTickets.forTable p.2.2.2)),
    scopeRows (p.1,NativeCodeExtras.uniform p.2.2.1))

theorem codeRows_polytime :
    ComputableInPolyTime codeRows encRootPacket (NativeCodeWeightedJoin.encRootLaws encName) := by
  let e := encPair NativeCodeExtras.encInput (encList NativeCodeFourierTickets.encPacket)
  have hs : ComputableInPolyTime (fun p : RootPacket => p.1) encRootPacket encScope :=
    fst encScope (encPair encCatalogue e)
  have hr : ComputableInPolyTime (fun p : RootPacket => p.2) encRootPacket (encPair encCatalogue e) :=
    snd encScope (encPair encCatalogue e)
  have hF := NativeCodeFourierTickets.forTable_polytime.comp hr.snd'.snd'
  have hFI := identifyRows_polytime.comp (hr.fst'.prod hF)
  have hE := NativeCodeExtras.uniform_polytime.comp hr.snd'.fst'
  have h₁ := scopeRows_polytime.comp (hs.prod hFI)
  have h₂ := scopeRows_polytime.comp (hs.prod hE)
  exact h₁.prod h₂

def liftPublicLetter (l : NativeLiteralFiveEmission.Letter) : Name × Bool :=
  (.inl l.1,l.2)

theorem liftPublicLetter_polytime :
    ComputableInPolyTime liftPublicLetter NativeLiteralFiveEmission.encLetter (encPair encName encBool) := by
  let e := NativeLiteralFiveEmission.encName
  let e' := encPair NativeCodeScopedTags.encPairKey NativeCodeExtras.encGen
  show ComputableInPolyTime (fun p : NativeLiteralFiveEmission.Letter => ((.inl p.1 : Name), p.2))
    (encPair e encBool) (encPair (encSum e e') encBool)
  exact ((sumInl e e').comp (fst e encBool)).prod (snd e encBool)

def liftPublicRow (t : NativeLiteralFiveEmission.WeightedWord) : NativeCodeWeightedJoin.WeightedRow Name :=
  (t.1.map liftPublicLetter,t.2)

theorem liftPublicRow_polytime :
    ComputableInPolyTime liftPublicRow NativeLiteralFiveEmission.encWeightedWord
      (NativeCodeWeightedJoin.encRow encName) := by
  let ew := NativeLiteralFiveEmission.encWord
  let em := encPair encNat encNat
  exact ((map liftPublicLetter_polytime).comp (fst ew em)).prod (snd ew em)

abbrev SuppliedInput := NativeLiteralFiveEmission.Result × List RootPacket

def encSuppliedInput : SuppliedInput ↪ List Bool :=
  encPair NativeLiteralFiveEmission.encResult (encList encRootPacket)

def joinInput (p : SuppliedInput) : NativeCodeWeightedJoin.Input Name :=
  (p.1.1.map liftPublicRow,p.2.map codeRows,[liftPublicLetter p.1.2])

theorem joinInput_polytime : ComputableInPolyTime joinInput
    encSuppliedInput (NativeCodeWeightedJoin.encInput encName) := by
  let ef := NativeLiteralFiveEmission.encResult
  let ec := encList encRootPacket
  have hf : ComputableInPolyTime (fun p : SuppliedInput => p.1) encSuppliedInput ef := fst ef ec
  have hc : ComputableInPolyTime (fun p : SuppliedInput => p.2) encSuppliedInput ec := snd ef ec
  have h₁ := (map liftPublicRow_polytime).comp hf.fst'
  have h₂ := (map codeRows_polytime).comp hc
  have h₃ := (liftPublicLetter_polytime.comp hf.snd').cons' (const [])
  exact h₁.prod (h₂.prod h₃)

def joined (p : SuppliedInput) : Output :=
  NativeCodeWeightedJoin.assemble (joinInput p)

theorem joined_polytime : ComputableInPolyTime joined encSuppliedInput encOutput :=
  (NativeCodeWeightedJoin.assemble_polytime encName).comp joinInput_polytime

theorem joined_marker (p : SuppliedInput) : (joined p).2 = [liftPublicLetter p.1.2] := rfl

theorem joined_normalized (p : SuppliedInput)
    (hF : (p.1.1.map NativeLiteralFiveEmission.rationalWeight).sum = 1)
    (hC : ∀ q ∈ p.2,
      NativeCodeWeightedJoin.totalMass (codeRows q).1 = 1 ∧
        NativeCodeWeightedJoin.totalMass (codeRows q).2 = 1)
    (hne : p.2 ≠ []) : NativeCodeWeightedJoin.totalMass (joined p).1 = 1 := by
  change (p.1.1.map (fun t => (t.2.1 : ℚ) / t.2.2)).sum = 1 at hF
  apply NativeCodeWeightedJoin.assemble_normalized
  · simpa only [joinInput, NativeCodeWeightedJoin.totalMass, NativeCodeWeightedJoin.expect,
      NativeCodeWeightedJoin.value, NativeLiteralFiveEmission.rationalWeight, liftPublicRow,
      List.map_map, Function.comp_def, mul_one] using hF
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact hC r hr
  · intro h
    exact hne (List.map_eq_nil_iff.mp h)

def ValidRootPacket (p : RootPacket) : Prop :=
  (∀ t ∈ p.2.2.2, (2 ^ NativeCodeMaskDraws.totalWidth t.2.1 ≤ t.2.1.1) ∧ 0 < t.2.2.2.2) ∧
    (p.2.2.2.map (fun t => NativeRootMassArithmetic.value t.2.2.2)).sum = 1 ∧
    0 < (NativeCodeExtras.extraWords p.2.2.1).length

theorem codeRows_mass (p : RootPacket) (h : ValidRootPacket p) :
    NativeCodeWeightedJoin.totalMass (codeRows p).1 = 1 ∧
      NativeCodeWeightedJoin.totalMass (codeRows p).2 = 1 := by
  rcases h with ⟨hP,hm,hE⟩
  constructor
  · have he := (NativeCodeFourierTickets.forTable_mass p.2.2.2 hP).trans hm
    simpa only [codeRows, scopeRows, identifyRows, NativeCodeWeightedJoin.totalMass,
      NativeCodeWeightedJoin.expect, NativeCodeWeightedJoin.value, NativeRootMassArithmetic.value,
      List.map_map, Function.comp_def, mul_one] using he
  · have hpos : ((NativeCodeExtras.extraWords p.2.2.1).length : ℚ) ≠ 0 := by positivity
    simp only [codeRows, scopeRows, NativeCodeWeightedJoin.totalMass, NativeCodeWeightedJoin.expect,
      NativeCodeWeightedJoin.value, NativeCodeExtras.uniform, List.map_map, Function.comp_def,
      Nat.cast_one, mul_one, List.map_const', List.sum_replicate, nsmul_eq_mul]
    have he : (NativeCodeExtras.extraWords p.2.2.1).length = (NativeCodeExtras.extraKeys p.2.2.1).length :=
      List.length_map ..
    rw [← he]
    simpa only [one_div] using mul_inv_cancel₀ hpos

theorem joined_normalized_forPackets (p : SuppliedInput)
    (hF : (p.1.1.map NativeLiteralFiveEmission.rationalWeight).sum = 1)
    (h : ∀ q ∈ p.2, ValidRootPacket q) (hne : p.2 ≠ []) :
    NativeCodeWeightedJoin.totalMass (joined p).1 = 1 :=
  joined_normalized p hF (fun q hq => codeRows_mass q (h q hq)) hne

abbrev PairedInput := (ℕ × ℕ) × List RootPacket
def encPairedInput : PairedInput ↪ List Bool := encPair (encPair encNat encNat) (encList encRootPacket)

noncomputable def pairedWithSuppliedCode {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) (p : PairedInput) : Output :=
  joined (NativeLiteralFiveEmission.pairedFiveCompiler eq es p.1,p.2)

theorem pairedWithSuppliedCode_polytime {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) :
    ComputableInPolyTime (pairedWithSuppliedCode eq es) encPairedInput encOutput := by
  let ei := encPair encNat encNat
  let ec := encList encRootPacket
  have hp := (NativeLiteralFiveEmission.pairedFiveCompiler_polytime eq es).comp (fst ei ec)
  exact joined_polytime.comp (hp.prod (snd ei ec))

theorem pairedWithSuppliedCode_normalized {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) (p : PairedInput)
    (h : ∀ q ∈ p.2, ValidRootPacket q) (hne : p.2 ≠ []) :
    NativeCodeWeightedJoin.totalMass (pairedWithSuppliedCode eq es p).1 = 1 := by
  unfold pairedWithSuppliedCode
  apply joined_normalized_forPackets _ ?_ h hne
  unfold NativeLiteralFiveEmission.pairedFiveCompiler NativeLiteralFiveEmission.fixedFiveCompiler
    NativeLiteralFiveEmission.compileTokens NativeLiteralFiveEmission.compileDense
  exact NativeLiteralFiveEmission.fromDense_law_total _


end HaltingLCS.NativeCodeJoinedEmitter

#print axioms HaltingLCS.NativeCodeJoinedEmitter.codeRows_polytime
#print axioms HaltingLCS.NativeCodeJoinedEmitter.joined_polytime
#print axioms HaltingLCS.NativeCodeJoinedEmitter.joined_normalized
#print axioms HaltingLCS.NativeCodeJoinedEmitter.joined_normalized_forPackets
#print axioms HaltingLCS.NativeCodeJoinedEmitter.pairedWithSuppliedCode_polytime
#print axioms HaltingLCS.NativeCodeJoinedEmitter.pairedWithSuppliedCode_normalized
