module

public import Papers.LowTotalDegree.TupleNativeMIPREPaddedSemantics
public import Papers.LowTotalDegree.TupleNativeAnswerProtocol
import Mathlib.Tactic

/-! Instantiate the native answer reduction's source interface with the actual
padded Cook–Levin constructor and its original accepting predicate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE MIPRE.SAT
open MIPRE.TM.CookLevin.Pad

variable {X Y : Type} {k : ℕ}

/-- Bounded answer strings form the finite original answer domain used by
the same-state, perfect completeness, and Schmidt-rank endpoints. -/
@[instance_reducible] noncomputable def nativePaddedSourceAnswerFintype (T : ℕ) :
    Fintype (SourceAnswer T) :=
  Fintype.ofInjective (sourceAnswerArray (2 * T) T)
    (sourceAnswerArray_injective Nat.lt_two_pow_self.le)

theorem nativeMIPREPaddedWidths_pos (T σ : ℕ) (i : Fin 5) :
    1 ≤ nativeMIPREPaddedWidths T σ i := innerDim_pos T σ

set_option maxRecDepth 6000 in
/-- The original question sampler is the only computational input here.
The protocol's accepting circuit and its correctness are both proved from
the published Cook–Levin description, for the same source words. -/
theorem nativeMIPREPaddedProtocol_instantiates (D : Decider) (n T Q σ : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (S : NativeSourceQuestions (nativeMIPREPaddedDrawSource D.prog n T Q σ left right el er) el er)
    (hV : ∀ u, Valid D.prog n T Q σ (nativeBoolPacket (el (left u).1))
      (nativeBoolPacket (er (right u).1))) :
    let W := nativeMIPREPaddedDrawSource D.prog n T Q σ left right el er
    ∃ (P : NativeValidClauseProgram W)
      (_C : AnswerCircuit (canonicalFiveLayout (nativeMIPREPaddedWidths T σ)
        (nativeMIPREPaddedGateBound n T Q σ))
        (fun u => (W.circuit u).1) (nativeMIPREPaddedAccept D n T left right el er)),
      ComputableInPolyTime (nativeAnswerProtocol S.left S.right P.gen)
        nativeProtocolInputEncoding nativeProtocolOutputEncoding := by
  let P := nativeMIPREPaddedValidClauseProgram D.prog n T Q σ left right el er S hV
  exact ⟨P, nativeMIPREPaddedAnswerCircuit D n T Q σ left right el er hV,
    nativeAnswerProtocol_polytime S.left_time S.right_time P.time⟩

end Papers.LowTotalDegree.Tuple
