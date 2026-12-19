module

public import Papers.LowTotalDegree.TupleNativeMIPREClauseSource
public import MIPRE.TM.CookLevin.Padded
import Mathlib.Tactic

/-! Instantiation of the native binary descriptor compiler with the actual
verified padded Cook–Levin five-block describer. The returned circuit is the
original ordered gate list, and the original promise and width are retained. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE MIPRE.Cost MIPRE.SAT MIPRE.TM.CookLevin
open MIPRE.TM.CookLevin.Pad MIPRE.TM.CookLevin.Desc

noncomputable def nativeMIPREPaddedDescriber (p : NativeMIPREWireCircuitInput) :
    Option (ℕ × List NativeRawClauseGate) :=
  nativeMIPREWireCircuitUniform Pad.describe p

theorem nativeMIPREPaddedDescriber_polytime :
    ComputableInPolyTime nativeMIPREPaddedDescriber nativeMIPREWireCircuitInputEncoding
      (encOption nativeSourceCircuitReadEncoding) :=
  nativeMIPREWireCircuitUniform_polytime Pad.describe

theorem nativeMIPREPaddedDescriber_arity (D : Prog) (n T Q σ : ℕ) (x y : BitStr) :
    (Pad.describe ((D, n, T, Q, σ), x, y)).inputs = 5 * innerDim T σ + 5 := by
  rw [Pad.describe_apply]
  rfl

theorem nativeMIPREPaddedDescriber_nonempty (D : Prog) (n T Q σ : ℕ) (x y : BitStr) :
    0 < (Pad.describe ((D, n, T, Q, σ), x, y)).size := by
  rw [Pad.describe_apply, Pad.circuit, Fml.toCircuit_size]
  exact Fml.size_pos _

noncomputable def nativeMIPREPaddedDescriberCap (n T Q σ : ℕ) : ℕ :=
  max (5 * innerDim T σ + 5) (roundUp Pad.gatePoly n T Q σ)

set_option maxRecDepth 6000 in
theorem nativeMIPREPaddedDescriber_exact (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y) :
    nativeMIPREPaddedDescriber
      ((nativeMIPREPaddedDescriberCap n T Q σ, (encode (D, n, T, Q, σ)).toBits), x, y) =
      some (5 * innerDim T σ + 5, mipreNativeGates (Pad.describe ((D, n, T, Q, σ), x, y))) := by
  have hi := nativeMIPREPaddedDescriber_arity D n T Q σ x y
  let cap := nativeMIPREPaddedDescriberCap n T Q σ
  have ha : (Pad.describe ((D, n, T, Q, σ), x, y)).inputs ≤ cap := by
    rw [hi]
    exact le_max_left (5 * innerDim T σ + 5) (roundUp Pad.gatePoly n T Q σ)
  have hcap : roundUp Pad.gatePoly n T Q σ ≤ cap :=
    le_max_right (5 * innerDim T σ + 5) (roundUp Pad.gatePoly n T Q σ)
  have hs : (Pad.describe ((D, n, T, Q, σ), x, y)).size ≤ cap :=
    (Pad.describe_size_le D n T Q σ x y hV).trans hcap
  change nativeMIPREWireCircuit Pad.describe (D, n, T, Q, σ) cap (x, y) = _
  have he := nativeMIPREWireCircuit_exact Pad.describe (D, n, T, Q, σ) x y
    (cap := cap) (Pad.describe_wellFormed ((D, n, T, Q, σ), x, y)) ha hs
  exact he.trans (congrArg (fun arity => some (arity, mipreNativeGates
    (Pad.describe ((D, n, T, Q, σ), x, y)))) hi)

/-- The exact source output and the published accepting-pair equivalence hold
for the same native parameter packet and the same promise. -/
theorem nativeMIPREPaddedDescriber_valid (D : Decider) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D.prog n T Q σ x y) :
    let C := Pad.describe ((D.prog, n, T, Q, σ), x, y)
    nativeMIPREPaddedDescriber
      ((nativeMIPREPaddedDescriberCap n T Q σ, (encode (D.prog, n, T, Q, σ)).toBits), x, y) =
      some (5 * innerDim T σ + 5, mipreNativeGates C) ∧
      C.DescribesDecider (innerDim T σ) (innerDim T σ) D n x y T ∧
      0 < C.size ∧ C.size ≤ roundUp Pad.gatePoly n T Q σ ∧
      RawClauseGate.ValidList (mipreRawGates C) (5 * innerDim T σ + 5) := by
  dsimp only
  refine ⟨nativeMIPREPaddedDescriber_exact D.prog n T Q σ x y hV,
    Pad.describe_describes D n T Q σ x y hV,
    nativeMIPREPaddedDescriber_nonempty D.prog n T Q σ x y,
    Pad.describe_size_le D.prog n T Q σ x y hV, ?_⟩
  rw [← nativeMIPREPaddedDescriber_arity D.prog n T Q σ x y]
  exact mipreRawGates_valid _ (Pad.describe_wellFormed _)

end Papers.LowTotalDegree.Tuple
