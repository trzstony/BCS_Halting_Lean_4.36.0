import NativeGridNumericFactors

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec

def stateGram (s : Board) (i j : ℕ) : CProgram := cpGram (dj s) (fun k i => stateFactor s (k,i)) i j
def aliceGram (s : Board) (x a i j : ℕ) : CProgram := cpGram (dp s) (aliceFactor s x a) i j
def bobGram (s : Board) (y b i j : ℕ) : CProgram := cpGram (dq s) (bobFactor s y b) i j

def cpOutcome (s : Board) (x y a b : ℕ) : Program :=
  (cpTraceProduct (dj s) (stateGram s)
    (cpKron (dq s) (aliceGram s x a) (bobGram s y b))).1

def cpAliceErrors (s : Board) : Program :=
  rangeSum (nx s) fun x => cpMeasurementError (dp s) 8 (aliceGram s x)
def cpBobErrors (s : Board) : Program :=
  rangeSum (ny s) fun y => cpMeasurementError (dq s) 2 (bobGram s y)

def cpNormError (s : Board) : Program := cpError (cpSub (cpTrace (dj s) (stateGram s)) cpOne)

def cpScore (s : Board) (w : ℕ → ℕ → RatCode) (accept : ℕ → ℕ → ℕ → ℕ → Bool) : Program :=
  rangeSum (nx s) fun x => rangeSum (ny s) fun y =>
    binary 4 (atom (w x y)) (rangeSum 8 fun a => rangeSum 2 fun b =>
      if accept x y a b then cpOutcome s x y a b else atom zeroCode)

def numericResidual (s : Board) (w : ℕ → ℕ → RatCode)
    (accept : ℕ → ℕ → ℕ → ℕ → Bool) (threshold : RatCode) : Program :=
  binary 2 (cpNormError s)
    (binary 2 (cpAliceErrors s)
      (binary 2 (cpBobErrors s)
        (binary 6 (atom zeroCode)
          (binary 2 (atom threshold) (unary 3 (cpScore s w accept))))))

end HaltingLCS.NativeGridFeasibility
