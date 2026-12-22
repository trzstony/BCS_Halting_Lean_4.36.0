import NativeAdaptiveTranscriptCore

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeAdaptiveTranscript
namespace Verifier
open Primrec

theorem acceptedForSeed_comp (V : Verifier) : Computable V.acceptedForSeed := by
  have hl : Computable (fun p : Input × ℕ => tuples (V.answerCount p.1) (V.rounds p.1)) := tuples_rec.to_comp.comp (V.answerCount_comp.comp Computable.fst)
    (V.rounds_comp.comp Computable.fst)
  let T := (Input × ℕ) × List ℕ
  have hp : Computable (fun p : T => (p.1.1,p.1.2,p.2)) :=
    (Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have hc := V.accept_comp.comp hp
  have hv := Computable.list_cons.comp (V.path_comp.comp hp) (Computable.const [])
  have hg : Computable₂ (fun (p : Input × ℕ) (l : List ℕ) => if V.accept (p.1,p.2,l) then [V.path (p.1,p.2,l)] else []) :=
    ((Computable.cond hc hv (Computable.const [])).of_eq (g := fun a : T =>
      if V.accept (a.1.1,a.1.2,a.2) then [V.path (a.1.1,a.1.2,a.2)] else []) fun a => by
      cases h : V.accept (a.1.1,a.1.2,a.2) <;> simp).to₂
  exact ComputableList.flatMap hl hg

def acceptedPaths (V : Verifier) (w : Input) : List (List Event) :=
  ((List.range (V.seedCount w)).map fun n => V.acceptedForSeed (w,n)).flatten

theorem acceptedPaths_comp (V : Verifier) : Computable V.acceptedPaths :=
  ComputableList.flatten.to_comp.comp
    (ComputableList.range_map V.seedCount_comp V.acceptedForSeed_comp.to₂)

end Verifier
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.acceptedPaths_comp
