import NativeLiteralBranchExact
import NativeRegistryComponentAdapter
import NativePairedRuntimeBridge

/-! The counted paired source supplies the literal rows and marked row.
The remaining inputs are certificates for the actual code block at each
registered root, not an assumed law or marker for the joined output. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeHaltingLCSSpecification

open NativeActualRootPackets NativeBasisParametricJoint
open NativeCodeScopedTags (Raw Name)
open NativeCodeWeightedJoin (Word RootLaws GoodRows expect renameWord)
open NativeCodeJoinedEmitter (liftPublicLetter)
open NativeLiteralBasisBridge (count)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt root markerPair)
open NativeStableRootCode (Model)
open LiteralTests (Root)
open scoped BigOperators

noncomputable section

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
variable (p : RawInput)

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "T" => tiles eq es p
local notation "mk" => marks eq es p
local notation "Z" => register eq es p
local notation "rs" => (Z).1.2
local notation "mrow" => (Z).2
local notation "S" => register_spec eq es p
local notation "test" => NativeKernelCompletePacketRuntime.packets
local notation "honest" => NativeCompleteHonestCatalogue.catalogue

def pairedRowRegistry : RowRegistry T rr hh :=
  actualRowRegistry T rs (S).width_eq (S).rows_correct mrow (S).mark_width

abbrev PairedModels :=
  (q : Root rr hh) → Model (codeVector (rowPairRegistry (pairedRowRegistry eq es p)) q)
    ((rowPairRegistry (pairedRowRegistry eq es p)).law q)

def pairedLiteralLaw (models : PairedModels eq es p) : NativeLiteralLaw T rr hh mk :=
  actualNativeLiteralLaw T rs (S).width_eq (S).rows_correct mrow (S).mark_width
    mk (S).mark_correct models

abbrev PairedCodeWire (models : PairedModels eq es p) :=
  (q : Root rr hh) → CodeGen (pairedLiteralLaw eq es p models).registry q ↪ Raw

def pairedWire (models : PairedModels eq es p) (encode : PairedCodeWire eq es p models) :
    JointName (pairedLiteralLaw eq es p models).registry ↪ Name :=
  scopedWireEmbedding (pairedLiteralLaw eq es p models).registry encode

def pairedRootCodeAt (q : Root rr hh) : RootLaws Name :=
  codeAt T rs mrow test honest q

theorem paired_register_count :
    Z = ((count T,rs),mrow) :=
  Prod.ext (Prod.ext (S).count_eq rfl) rfl

theorem paired_join_input_eq :
    actualJoinedInput eq es p = joinFromRegister test honest ((count T,rs),mrow) := by
  change joinFromRegister test honest Z = _
  exact congrArg (joinFromRegister test honest) (paired_register_count eq es p)

set_option genInjectivity false in
structure PairedRootCodeCertificate (models : PairedModels eq es p)
    (encode : PairedCodeWire eq es p models) (q : Root rr hh) : Prop where
  good :
    GoodRows (SentWord (pairedLiteralLaw eq es p models) (pairedWire eq es p models encode))
      (pairedRootCodeAt eq es p q).1 ∧
    GoodRows (SentWord (pairedLiteralLaw eq es p models) (pairedWire eq es p models encode))
      (pairedRootCodeAt eq es p q).2
  mean : ∀ c : Word Name → ℚ,
    (expect c (pairedRootCodeAt eq es p q).1 + expect c (pairedRootCodeAt eq es p q).2) / 2 =
    ∑ w : CodeWord (pairedLiteralLaw eq es p models).registry q,
      additiveWeight (pairedLiteralLaw eq es p models).registry
        (pairedLiteralLaw eq es p models).rational q w *
          c (renameWord (pairedWire eq es p models encode)
            (codeWord (pairedLiteralLaw eq es p models).registry q w))

attribute [local irreducible] tiles marks register actualRegistryRows

def pairedComponents (models : PairedModels eq es p) (encode : PairedCodeWire eq es p models)
    (certificate : ∀ q : Root rr hh, PairedRootCodeCertificate eq es p models encode q) :
    NumericComponents (pairedLiteralLaw eq es p models)
      (pairedWire eq es p models encode) (actualJoinedInput eq es p) := by
  rw [paired_join_input_eq eq es p]
  apply numericComponentsOfRootCertificates T
    (pairedLiteralLaw eq es p models) (pairedWire eq es p models encode) rs mrow test honest
  · exact nativeLiteralBranch_good T rs (S).width_eq (S).rows_correct mrow (S).mark_width
      mk (S).mark_correct models encode
  · exact nativeLiteralBranch_cost T rs (S).width_eq (S).rows_correct mrow (S).mark_width
      mk (S).mark_correct models encode
  · exact fun q => (certificate q).good
  · exact fun q => (certificate q).mean

theorem paired_exact_marker (models : PairedModels eq es p)
    (encode : PairedCodeWire eq es p models) :
    renameWord (pairedWire eq es p models encode) (nativeMarker (pairedLiteralLaw eq es p models)) =
      (actualJoinedInput eq es p).2.2 := by
  rw [paired_join_input_eq eq es p]
  change _ = [liftPublicLetter (root markerPair mrow false)]
  exact exact_emitted_marker T rs (S).width_eq (S).rows_correct mrow (S).mark_width
    mk (S).mark_correct models encode

def runtimeEvidence_of_pairedCertificates (models : PairedModels eq es p)
    (encode : PairedCodeWire eq es p models)
    (certificate : ∀ q : Root rr hh, PairedRootCodeCertificate eq es p models encode q) :
    RuntimeEvidence eq es p :=
  runtimeEvidence_of_components eq es p (pairedLiteralLaw eq es p models)
    (pairedWire eq es p models encode) (pairedComponents eq es p models encode certificate)
    (paired_exact_marker eq es p models encode)

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.paired_register_count
#print axioms HaltingLCS.NativeHaltingLCSSpecification.paired_join_input_eq
#print axioms HaltingLCS.NativeHaltingLCSSpecification.pairedComponents
#print axioms HaltingLCS.NativeHaltingLCSSpecification.paired_exact_marker
#print axioms HaltingLCS.NativeHaltingLCSSpecification.runtimeEvidence_of_pairedCertificates
