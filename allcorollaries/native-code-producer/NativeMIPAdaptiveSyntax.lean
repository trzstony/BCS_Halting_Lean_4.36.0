import NativeMIPVerifierEffective
import NativeAdaptiveTranscript
import NativeAdaptiveDataGeometry

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript

abbrev OneRound := NativeMIPVerifierCode.Verifier

def oneSeed (p : Prefix) : NativeMIPVerifierCode.SeedInput := (p.1,p.2.1)

theorem oneSeed_rec : Primrec oneSeed := Primrec.fst.pair (Primrec.fst.comp Primrec.snd)

/-- A one-round two-prover game is run by asking each party exactly once.
The second question is independent of the first answer. -/
def oneQuery (V : OneRound) (p : Prefix) : Query :=
  if p.2.2.isEmpty then (0,V.alice (oneSeed p)) else (1,V.bob (oneSeed p))

def oneAccept (V : OneRound) (p : Prefix) : Bool :=
  V.accept (oneSeed p,(p.2.2.getD 0 0,p.2.2.getD 1 0))

theorem oneQuery_comp (V : OneRound) : Computable (oneQuery V) := by
  let hn : Computable (fun p : Prefix => p.2.2.length) :=
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).to_comp
  have ht : Computable (fun p : Prefix => decide (p.2.2.length = 0)) :=
    (Primrec.eq.decide.to_comp.comp hn (Computable.const 0))
  have ha := (Computable.const (0 : ℕ)).pair (V.alice_comp.comp oneSeed_rec.to_comp)
  have hb := (Computable.const (1 : ℕ)).pair (V.bob_comp.comp oneSeed_rec.to_comp)
  apply (Computable.cond ht ha hb).of_eq
  intro p
  cases h : p.2.2 <;> simp [oneQuery,h]

theorem oneAccept_comp (V : OneRound) : Computable (oneAccept V) := by
  have hlist : Primrec (fun p : Prefix => p.2.2) := Primrec.snd.comp Primrec.snd
  have h0 := (Primrec.list_getD 0).comp hlist (Primrec.const 0)
  have h1 := (Primrec.list_getD 0).comp hlist (Primrec.const 1)
  exact V.accept_comp.comp (oneSeed_rec.pair (h0.pair h1)).to_comp

def ofOneRound (V : OneRound) : Verifier where
  provers := fun _ => 2
  seedBits := V.seedBits
  rounds := fun _ => 2
  answerBits := V.answerBits
  query := oneQuery V
  accept := oneAccept V
  provers_comp := Computable.const 2
  seedBits_comp := V.seed_comp
  rounds_comp := Computable.const 2
  answerBits_comp := V.answer_comp
  query_comp := oneQuery_comp V
  accept_comp := oneAccept_comp V

theorem ofOneRound_wellFormed (V : OneRound) : (ofOneRound V).WellFormed := by
  intro w s hs a ha h
  change (oneQuery V (w,s,a)).1 < 2
  cases a <;> simp [oneQuery]

theorem ofOneRound_path (V : OneRound) (w : Input) (s a b : ℕ) :
    (ofOneRound V).path (w,s,[a,b]) =
      [(Encodable.encode (1, ([] : History), V.bob (w,s)),1,b),
       (Encodable.encode (0, ([] : History), V.alice (w,s)),0,a)] := by
  simp [Verifier.path,Verifier.event,Verifier.prefixAt,Verifier.answerAt,
    Verifier.localHistory,ofOneRound,oneQuery,oneSeed,List.range_succ]

theorem ofOneRound_accept (V : OneRound) (w : Input) (s a b : ℕ) :
    (ofOneRound V).accept (w,s,[a,b]) = V.accept ((w,s),(a,b)) := rfl

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.ofOneRound
#print axioms HaltingLCS.NativeAdaptiveTranscript.ofOneRound_path
