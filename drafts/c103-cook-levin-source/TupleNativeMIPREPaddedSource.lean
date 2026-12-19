module

public import Papers.LowTotalDegree.TupleNativeMIPREPaddedDescriber
import Mathlib.Tactic

/-! The actual Cook–Levin circuit family supplies the native clause-program
hypothesis for the answer reducer when the source question words are generated
in native polynomial time. No circuit construction callback is assumed. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE MIPRE.Cost MIPRE.SAT
open MIPRE.TM.CookLevin MIPRE.TM.CookLevin.Pad MIPRE.TM.CookLevin.Desc

noncomputable def nativeMIPREPaddedWidths (T σ : ℕ) : Fin 5 → ℕ := fun _ => innerDim T σ

noncomputable def nativeMIPREPaddedGateBound (n T Q σ : ℕ) : ℕ :=
  roundUp Pad.gatePoly n T Q σ

theorem nativeMIPREPaddedInputCount (T σ : ℕ) :
    clauseInputCount (nativeMIPREPaddedWidths T σ) = 5 * innerDim T σ + 5 := by
  simp [clauseInputCount, nativeMIPREPaddedWidths]

theorem nativeMIPREPaddedGateBound_pos (n T Q σ : ℕ) :
    0 < nativeMIPREPaddedGateBound n T Q σ := by
  exact Nat.two_pow_pos _

variable {X Y : Type} {k : ℕ}

noncomputable def nativeMIPREPaddedDrawSource
    (D : Prog) (n T Q σ : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) :
    BinaryDrawSource (nativeMIPREPaddedWidths T σ) (nativeMIPREPaddedGateBound n T Q σ) k X Y where
  left := left
  right := right
  circuit u :=
    let p : DescInput := ((D, n, T, Q, σ), nativeBoolPacket (el (left u).1),
      nativeBoolPacket (er (right u).1))
    ((RawClauseGate.compile (mipreRawGates (Pad.describe p))
      (clauseInputCount (nativeMIPREPaddedWidths T σ)) _
      (nativeMIPREPaddedGateBound_pos n T Q σ)).toCheck (by unfold clauseInputCount; omega),
      Pad.describe.timeBound.eval (esize p))

set_option maxRecDepth 6000 in
/-- With the original question routines, the cited circuit family now carries
all of the native source hypotheses of the existing answer protocol. -/
noncomputable def nativeMIPREPaddedValidClauseProgram
    (D : Prog) (n T Q σ : ℕ)
    (left : BinaryWord (Fin k) → X × ℕ) (right : BinaryWord (Fin k) → Y × ℕ)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (S : NativeSourceQuestions (nativeMIPREPaddedDrawSource D n T Q σ left right el er) el er)
    (hV : ∀ u, Valid D n T Q σ (nativeBoolPacket (el (left u).1))
      (nativeBoolPacket (er (right u).1))) :
    NativeValidClauseProgram (nativeMIPREPaddedDrawSource D n T Q σ left right el er) := by
  refine nativeMIPREValidClauseProgram _ el er S Pad.describe (D, n, T, Q, σ)
    (nativeMIPREPaddedGateBound_pos n T Q σ) (fun _ => Pad.describe_wellFormed _)
    ?_ ?_ (fun _ => rfl)
  · intro u
    rw [nativeMIPREPaddedInputCount]
    exact nativeMIPREPaddedDescriber_arity D n T Q σ _ _
  · intro u
    exact ⟨nativeMIPREPaddedDescriber_nonempty D n T Q σ _ _,
      Pad.describe_size_le D n T Q σ _ _ (hV u)⟩

end Papers.LowTotalDegree.Tuple
