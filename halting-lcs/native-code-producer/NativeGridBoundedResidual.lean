import NativeGridFixedResidual
import NativeGridLiteralTransport
import NativeGridBoardIndex

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open GridGame.FixedGame
open NativeHaltingLCSSpecification (BoundedSuccess Decoded)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes

theorem boundedSuccess_iff_zero (L : List FinalWord) (D : ℕ) (t : ℚ)
    (hL : ∀ r ∈ L, NativeFinalListGame.ValidEncodedRow r)
    [Nonempty (Fin (Decoded L).length)] :
    let q := (rows L,D,D)
    let s := board q
    BoundedSuccess L D (t : ℝ) ↔
      ∃ z ∈ cube (coordCount s),
        (residual (boardEnums s) (symbolic (boardCoordIndex s))
          (fun x y => ratValue (weightCanonical q (x.val,y.val)))
          (fun x y a b => payoff q (x.val,y.val,a.val,b.val)) t).real z = 0 := by
  let q := (rows L,D,D)
  let s := board q
  let w := fun x : Fin (nx s) => fun y : Fin (ny s) =>
    ratValue (weightCanonical q (x.val,y.val))
  let G := numericGame (rows L) (numeric_nonempty L)
  have hw (x : Fin (nx s)) (y : Fin (ny s)) : (w x y : ℝ) = G.questionWeight x y := by
    change (ratValue (weightCanonical (rows L,D,D) (x.val,y.val)) : ℝ) = _
    rw [canonical_value]
    exact weight_eq (rows L) (numeric_nonempty L) D D x y
  have hp (x : Fin (nx s)) (y : Fin (ny s)) (a : Fin 8) (b : Fin 2) :
      G.predicate x y a b = payoff q (x.val,y.val,a.val,b.val) :=
    predicate_eq (rows L) (numeric_nonempty L) D D x y a b
  have hmat := fixed_iff_residual G (boardEnums s) (boardCoordIndex s) w hw t
  have hpred : G.predicate = fun x y a b => payoff q (x.val,y.val,a.val,b.val) :=
    funext fun x => funext fun y => funext fun a => funext fun b => hp x y a b
  rw [hpred] at hmat
  exact (boundedSuccess_iff_numeric L hL D (t : ℝ)).trans hmat

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.boundedSuccess_iff_zero
