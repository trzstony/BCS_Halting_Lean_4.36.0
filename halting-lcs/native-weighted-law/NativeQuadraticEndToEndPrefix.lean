import NativeQuadraticOutputEvidence
import NativeQuadraticRootRuntime
import NativeQuadraticActualPrefixSpecification

/-! The exact quadratic registry, joined law, wire embedding, and serialized
output identity. Separate this from the occurrence certificate to keep
large executable definitions opaque across the module boundary. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 5500
open scoped BigOperators
namespace HaltingLCS.NativeQuadraticEndToEndEvidence
open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeQuadraticJoinedCompiler (register register_spec joinFromRegister outputData_exact RawInput)
open NativeActualRootPackets (tiles marks)
open NativeQuadraticRowRegistry NativeQuadraticOutputEvidence NativeQuadraticAnalytic
open NativeQuadraticRootRuntime NativeQuadraticRootCode
open NativeQuadraticBasisBridge (count)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt markerPair root)
open NativeQuadraticFiveEmission (coeffWire coeffWire_interpret)
open NativeCodeScopedTags (Raw Name Public identify scopeName)
open NativeCodeJoinedEmitter (codeRows liftPublicLetter)
open NativeCodeWeightedJoin (GoodRows renameWord expect)
open NativeRootRegistry (pairCode)
open NativeActualPairedRootCode (packetLabels extraInput pairedInputTag)
open LiteralTests (Root)

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.register
  NativeQuadraticJoinedCompiler.outputData
  NativeCompleteHonestCatalogue.data NativeCompleteHonestCatalogue.emit
  NativeKernelCompletePacketRuntime.packets NativeRootKernelChecks.compileInput
  NativeActualRootSelectedModel.model NativeActualRootSelectedProjections.genEquiv
  NativeQuadraticRowRegistry.rootInput NativeQuadraticRowRegistry.fractions NativeQuadraticRowRegistry.μroot
  NativeActualRootPackets.tiles NativeActualRootPackets.marks
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "T" => tiles eq es p
local notation "mk" => marks eq es p
local notation "Z" => register eq es p
local notation "rs" => (Z).1.2
local notation "mrow" => (Z).2
local notation "S" => register_spec eq es p
local notation "Q" => Root rr hh

def registry : RowRegistry T rr hh :=
  actualRowRegistry T rs (S).width_eq (S).rows_correct mrow (S).mark_width

local notation "R" => registry eq es p
def literalLaw : QuadraticLiteralLaw T rr hh mk :=
  actualQuadraticLiteralLaw T rs (S).width_eq (S).rows_correct mrow (S).mark_width mk (S).mark_correct
    (actualModels R)
local notation "L" => literalLaw eq es p
local notation "D" => (L).registry

def codeEncode (q : Q) : CodeGen D q ↪ Raw := NativeQuadraticRootRuntime.encode R q
def jointWire : JointName D ↪ Name := scopedWireEmbedding D (codeEncode eq es p)
local notation "E" => jointWire eq es p

private theorem register_count : Z = ((count T,rs),mrow) :=
  Prod.ext (Prod.ext (S).count_eq rfl) rfl

theorem outputExact :
    NativeRevisionQuadraticCompiler.z eq es p =
      NativeCodeWeightedJoin.assemble (joinFromRegister ((count T,rs),mrow)) := by
  change NativeQuadraticJoinedCompiler.outputData eq es p = _
  have hReg : NativeQuadraticJoinedCompiler.registryInput
      (NativeQuadraticJoinedCompiler.countedPrefix eq es p) = Z := by
    unfold register
    rfl
  rw [outputData_exact,hReg,register_count eq es p]


#print axioms literalLaw
#print axioms jointWire
#print axioms outputExact
end
end HaltingLCS.NativeQuadraticEndToEndEvidence
