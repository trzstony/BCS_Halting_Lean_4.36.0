module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCircuitAction
public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
import Mathlib.Tactic

/-! The tracial action from the exact compiler's top list. Its local
operator-error estimates remain hypotheses, to be obtained from block
selection rather than assumed in a completed soundness theorem. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCompilerGermAction
open Filter PrecisionCircuitAction PrecisionFiniteCompiler
open ElementaryGermAction MatrixGroupGeneration MatrixMachineSubgroups MatrixMachineWitness
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (value)

variable {ι : Type} (n : ℕ)
variable (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator)
variable (depth : ι → ℕ)

def testCarrier (i : ι) : Set (UnitsTop (n + 1)) :=
  {x | ∃ v ∈ (setup n (depth i) (f i) (w i)).top,
    value (pValue (n + 1)) v = topEmbed (n + 1) x}

theorem testCarrier_eq (i : ι) :
    testCarrier n f w depth i =
      available (n + 1) f w depth (PrecisionLambda.lambdaWords (n + 1)) i :=
  rfl

theorem exists_compiled_action (ω : Filter ι) (dim : ι → ℕ)
    (T : GrowingLocalAction.Tests (G := UnitsTop (n + 1)) ω dim)
    (hT : ∀ i, testCarrier n f w depth i ⊆ T.available i)
    (hd : ∀ d : ℕ, ∀ᶠ i in ω, d ≤ depth i) :
    ∃ g : S ω f w → ι → A, (∀ b, (g b : Germ ω A) = b.val) ∧
      ∃ ρ : EL (n := Fin (n + 1 + 3)) ω (S ω f w) →*
          TracialUnitaryQuotient.GroupQuotient ω dim,
        ∀ a : R ω (n + 1) f w, ρ (root ω (S ω f w) a) =
          TracialUnitaryQuotient.q ω dim (fun i => T.value i (generator ω (S ω f w) g a i)) := by
  exact exists_representation ω (n + 1) f w depth (PrecisionLambda.lambdaWords (n + 1)) dim T hT hd

end Papers.LowTotalDegree.BCSHalting.PrecisionCompilerGermAction
