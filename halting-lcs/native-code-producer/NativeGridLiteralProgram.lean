import NativeGridLiteralWire
import NativeGridLiteralNumericGame
import NativeGridNumericGame
import NativeGridNumericCorrespondence

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec
open GridGame.FixedGame

def request (p : List WireRow × ℕ × ℕ) : List Row × ℕ × ℕ :=
  (rows p.1,p.2)

theorem request_rec : Primrec request := (rows_rec.comp fst).pair snd

abbrev natQuery := List WireRow × ℕ × ℕ

def emittedProgram (t : ℚ) (p : natQuery) : Program × ℕ :=
  let q := request p
  (numericResidual (board q) (fun x y => weightCanonical q (x,y))
    (fun x y a b => payoff q (x,y,a,b)) (ofRat t), coordCount (board q))

theorem emittedProgram_rec (t : ℚ) : Primrec (emittedProgram t) := by
  have hs := board_rec.comp request_rec
  have hw := (weightCanonical_rec.comp (request_rec.comp fst) snd).to₂
  have hp := (payoff_rec.comp (request_rec.comp fst) snd).to₂
  exact (numericResidual_rec hs hw hp (const (ofRat t))).pair (coordCount_rec.comp hs)

theorem emittedFails_re (t : ℚ) : REPred (fun p : natQuery => Fails (emittedProgram t p)) :=
  (show Partrec _ from fails_re).comp (emittedProgram_rec t).to_comp

theorem emittedProgram_exact (t : ℚ) (p : natQuery)
    (hd : ∀ r ∈ (request p).1, r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.2.1 ≠ r.2.2.1) :
    let q := request p
    let s := board q
    let e := GridGame.FixedGame.residual (boardEnums s) (symbolic (boardCoordIndex s))
      (fun x y => ratValue (weightCanonical q (x.val,y.val)))
      (fun x y a b => payoff q (x.val,y.val,a.val,b.val)) t
    (¬ ∃ z ∈ cube (coordCount s), e.real z = 0) ↔ Fails (emittedProgram t p) := by
  let q := request p
  let s := board q
  let e := GridGame.FixedGame.residual (boardEnums s) (symbolic (boardCoordIndex s))
      (fun x y => ratValue (weightCanonical q (x.val,y.val)))
      (fun x y a b => payoff q (x.val,y.val,a.val,b.val)) t
  change (¬ ∃ z ∈ cube (coordCount s), e.real z = 0) ↔ Fails (emittedProgram t p)
  have hw (x : Fin (nx s)) (y : Fin (ny s)) :
      ofRat (ratValue (weightCanonical q (x.val,y.val))) = weightCanonical q (x.val,y.val) := by
    obtain ⟨h1,h2,h3⟩ := hd _ (List.get_mem q.1 x)
    exact weightCanonical_is_canonical q.1 q.2.1 q.2.2 x y h1 h2 h3
  rw [infeasible_iff_compiled_fails e (fun z _ => residual_nonneg _ _ _ _ _ z)]
  have he : e.compile = (emittedProgram t p).1 := numeric_residual_eq s
    (fun x y => weightCanonical q (x,y)) (fun x y a b => payoff q (x,y,a,b)) t hw
  rw [he]
  rfl

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.emittedFails_re
