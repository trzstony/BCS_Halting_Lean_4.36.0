import NativeGroupPromiseGap

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace HaltingLCS.NativeGroupPromiseCode
open Turing.MultiTapeTM ComputableInPolyTime
open NativeCodeScopedTags (Name encName)
open NativeCodeWeightedJoin (Word encWord)
open NativeFinitePresentationAlphabet (Alphabet supportNames)
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification (outputData erase_output_weights_polytime)

noncomputable section

@[instance_reducible] def nameDecEq : DecidableEq Name := Classical.decEq Name
attribute [local instance] nameDecEq

abbrev Bare := List Name × List (Word Name) × Word Name
abbrev InstanceCode := ℕ × List (Word ℕ) × Word ℕ
def encBare : Bare ↪ List Bool :=
  encPair (encList encName) (encPair (encList (encWord encName)) (encWord encName))
def encInstance : InstanceCode ↪ List Bool :=
  encPair encUnary (encPair (encList (encWord encUnary)) (encWord encUnary))

def encodeLetter (p : List Name × (Name × Bool)) : ℕ × Bool :=
  (@List.idxOf Name instBEqOfDecidableEq p.2.1 p.1,p.2.2)

def encodeWord (p : List Name × Word Name) : Word ℕ :=
  p.2.map (fun l => encodeLetter (p.1,l))

def encodeInstance (p : Bare) : InstanceCode :=
  (p.1.length, p.2.1.map (fun w => encodeWord (p.1,w)), encodeWord (p.1,p.2.2))

theorem encodeWord_polytime :
    ComputableInPolyTime encodeWord
      (encPair (encList encName) (encWord encName)) (encWord encUnary) := by
  let e := encPair (encList encName) (encWord encName)
  let l := encPair encName encBool
  have inv := (fst (encList encName) (encWord encName)).comp (fst e l)
  have z := snd e l
  exact mapWithInput (snd (encList encName) (encWord encName))
    ((idxOfWithInput inv z.fst').prod z.snd')

theorem encodeInstance_polytime :
    ComputableInPolyTime encodeInstance encBare encInstance := by
  let e := encWord encName
  have hi := fst (encList encName) (encPair (encList e) e)
  have hw := snd (encList encName) (encPair (encList e) e)
  have hl := (length encName).comp hi
  change ComputableInPolyTime _ _ (encPair encUnary (encPair (encList (encWord encUnary)) (encWord encUnary)))
  exact hl.prod ((mapWith encodeWord_polytime hi hw.fst').prod
    (encodeWord_polytime.comp (hi.prod hw.snd')))

def emittedCode {nq ns : ℕ}
    (eq : BinaryPairedPrefix.States ≃ Fin nq) (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
    (p : RawInput) : InstanceCode :=
  let x := outputData eq es p
  encodeInstance (supportNames x, x.1.map Prod.fst,x.2)

theorem emittedCode_polytime {nq ns : ℕ}
    (eq : BinaryPairedPrefix.States ≃ Fin nq) (es : BinaryUniversalPrefix.Tape ≃ Fin ns) :
    ComputableInPolyTime (emittedCode eq es) encRaw encInstance :=
  encodeInstance_polytime.comp (erase_output_weights_polytime (eq := eq) (es := es))

end
end HaltingLCS.NativeGroupPromiseCode

#print axioms HaltingLCS.NativeGroupPromiseCode.emittedCode_polytime
