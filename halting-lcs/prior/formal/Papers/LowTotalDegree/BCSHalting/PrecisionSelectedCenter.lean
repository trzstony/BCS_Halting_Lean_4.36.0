module
public import Papers.LowTotalDegree.BCSHalting.PrecisionActionBoundary
import Mathlib.Tactic

/-! From the finite center boundary and detecting-mark hypotheses,
construct the compiled elementary action in the same detected corner. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenter
open Matrix Filter MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCompiledConsequences PrecisionCircuitAction
open PrecisionTableAction PrecisionWorstWords PrecisionActionBoundary PrecisionPolarAction
open CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope UniformWordProjections
open CenterSignRounding CenterMarkovBoundary
open FourRelatorCompiler (Generator)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ} {N k : ℕ → ℕ} {J Y : ℕ → Type}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Nonempty (Fin (N i))]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

theorem exists_action_of_center_boundary (l : Filter ℕ)
    (f : ℕ → Fin 4 → RelatorExpr Generator) (w : ℕ → RelatorExpr Generator)
    (hk : ∀ i, 0 < k i) (hdepth : Tendsto k l atTop) (h : Bounds n)
    (U : (i : ℕ) → Letter (n + 1) → unitary (M i))
    (hU : ∀ i, Passes (hk i) (setup n (k i) (f i) (w i)) h (U i))
    (A : ∀ i, Atoms (J i) (Fin (N i))) (s : (i : ℕ) → Y i → J i → Bool)
    (hp : ∀ i, Partition (fun y => cutProj (A i) (s i y)))
    (hn : ∀ i y, cutProj (A i) (s i y) ≠ 0)
    (hboundary : Tendsto (fun i => ∑ y, WeightedCutBoundary.boundary
      (CenterMarkovNormalized.w (A i) (generatorMeasured (U i))) (s i y)) l (𝓝 0))
    (d other : (i : ℕ) → Y i → ℝ) (hd : ∀ i y, d i y ≤ 4)
    (ho : ∀ i y, 0 ≤ other i y) (ex : (i : ℕ) → Finset (Y i))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, mass (cutProj (A i) (s i y)) * d i y)
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (cutProj (A i) (s i y)))
      (ex i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, mass (cutProj (A i) (s i y)) * other i y) l (𝓝 0)) :
    ∃ (y : (i : ℕ) → Y i) (B : ∀ i, CornerCoordinates (cutProj (A i) (s i (y i))))
      (V : ∀ i, Token n f w k i → CornerUnitary (cutProj (A i) (s i (y i)))),
      (∀ᶠ i in l, y i ∉ ex i ∧ 1 / 8 ≤ d i (y i)) ∧
      Tendsto (fun i => other i (y i)) l (𝓝 0) ∧
      ∃ g : S l f w → ℕ → MatrixMachineWitness.A,
        (∀ a, (g a : Germ l MatrixMachineWitness.A) = a.val) ∧
        ∃ ρ : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l f w) →*
            TracialUnitaryQuotient.GroupQuotient l (fun i => rank (B i)),
          ∀ a : R l (n + 1) f w, ρ (ElementaryGermAction.root l (S l f w) a) =
            TracialUnitaryQuotient.q l (fun i => rank (B i))
              (fun i => read n f w k (fun j => rank (B j)) (fun j t => cornerUnitary (B j) (V j t))
                i (ElementaryGermAction.generator l (S l f w) g a i)) := by
  obtain ⟨b, hb, hc, hB⟩ :=
    exists_worst_envelope_from_boundary l f w hk hdepth h U hU A s hp hboundary
  obtain ⟨y, B, V, hy, ho', _, g, hg, ρ, hρ⟩ :=
    exists_selected_action n k N f w l Y hk hdepth h U hU (fun i y => cutProj (A i) (s i y))
      hp hn b hb hc d other hd ho ex ζ hζ hdet hEx hmean hB
  exact ⟨y, B, V, hy, ho', g, hg, ρ, hρ⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenter
