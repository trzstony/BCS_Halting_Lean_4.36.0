module
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterLocalError
public import Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic
import Mathlib.Tactic

/-! Selected compiled corners satisfy eventual expansion and have vanishing
relative exit, together with the existing uniform polar-word error. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionExpandedCenter
open Matrix Filter Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCompiledConsequences PrecisionCircuitAction
open PrecisionTableAction PrecisionWorstWords PrecisionActionBoundary PrecisionPolarAction
open CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope UniformWordProjections
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open WeightedAlmostErgodic WeightedCutBoundary WeightedCutIteration
open WeightedCutGlobal WeightedExpansionMasks
open PrecisionSelectedCenterLocalError
open FourRelatorCompiler (Generator)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ} {N k : ℕ → ℕ} {J Y : ℕ → Type}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Nonempty (Fin (N i))]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

theorem exists_expanding_action (l : Filter ℕ)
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
    {c : ℝ}
    (hex : ∀ i y, y ∉ ex i →
      Expands (μ (A i)) (fun T => boundary
        (CenterMarkovNormalized.w (A i) (generatorMeasured (U i))) (cutBits T)) c
        (univ.filter (fun j => s i y j = true)))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, mass (cutProj (A i) (s i y)) * d i y)
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (cutProj (A i) (s i y)))
      (ex i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, mass (cutProj (A i) (s i y)) * other i y) l (𝓝 0)) :
    ∃ (y : (i : ℕ) → Y i) (B : ∀ i, CornerCoordinates (cutProj (A i) (s i (y i))))
      (V : ∀ i, Token n f w k i → CornerUnitary (cutProj (A i) (s i (y i))))
      (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧
      (∀ i a, ‖(topMeasurement n k N f w U i a : M i) * cutProj (A i) (s i (y i)) -
        (V i a).val‖ / Real.sqrt (cutProj (A i) (s i (y i))).trace.re ≤ ε i) ∧
      (∀ᶠ i in l, y i ∉ ex i ∧ 1 / 8 ≤ d i (y i)) ∧
      (∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary
        (CenterMarkovNormalized.w (A i) (generatorMeasured (U i))) (cutBits T)) c
        (univ.filter (fun j => s i (y i) j = true))) ∧
      Tendsto (fun i => boundary
        (CenterMarkovNormalized.w (A i) (generatorMeasured (U i))) (s i (y i)) /
        cutMass (μ (A i)) (s i (y i))) l (𝓝 0) ∧
      Tendsto (fun i => other i (y i)) l (𝓝 0) ∧
      ∃ g : S l f w → ℕ → MatrixMachineWitness.A,
        (∀ a, (g a : Germ l MatrixMachineWitness.A) = a.val) ∧
        ∃ ρ : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l f w) →*
            TracialUnitaryQuotient.GroupQuotient l (fun i => rank (B i)),
          ∀ a : R l (n + 1) f w, ρ (ElementaryGermAction.root l (S l f w) a) =
            TracialUnitaryQuotient.q l (fun i => rank (B i))
              (fun i => read n f w k (fun j => rank (B j)) (fun j t => cornerUnitary (B j) (V j t))
                i (ElementaryGermAction.generator l (S l f w) g a i)) := by
  let W (i : ℕ) := CenterMarkovNormalized.w (A i) (generatorMeasured (U i))
  let q (i : ℕ) (y : Y i) := cutProj (A i) (s i y)
  have hmass (i : ℕ) (y : Y i) : 0 < mass (q i y) :=
    mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y)
  have hm (i : ℕ) (y : Y i) : cutMass (μ (A i)) (s i y) = mass (q i y) := by
    rw [CenterPolarFixed.cutMass_normalized]
    simp only [mass, q, Fintype.card_fin]
  let e (i : ℕ) (y : Y i) := boundary (W i) (s i y) / cutMass (μ (A i)) (s i y)
  have he (i : ℕ) (y : Y i) : 0 ≤ e i y :=
    div_nonneg (by
      unfold boundary
      exact sum_nonneg fun x _ => sum_nonneg fun j _ =>
        ite_nonneg (w_nonneg (A i) (generatorMeasured (U i)) x j) le_rfl)
      ((hm i y).symm ▸ (hmass i y).le)
  have he_mean : Tendsto (fun i => ∑ y, mass (q i y) * e i y) l (𝓝 0) := by
    apply hboundary.congr'
    filter_upwards with i
    apply sum_congr rfl
    intro y _
    change boundary (W i) (s i y) = mass (q i y) *
      (boundary (W i) (s i y) / cutMass (μ (A i)) (s i y))
    rw [hm, ← mul_div_assoc, mul_div_cancel_left₀ _ (hmass i y).ne']
  have hmean' : Tendsto (fun i => ∑ y, mass (q i y) * (other i y + e i y)) l (𝓝 0) := by
    simpa only [mul_add, sum_add_distrib, add_zero, q] using hmean.add he_mean
  obtain ⟨y, B, V, ε, hε, hpol, hy, htotal, g, hg, ρ, hρ⟩ :=
    exists_action_with_small_polar_error l f w hk hdepth h U hU A s hp hn hboundary
      d (fun i y => other i y + e i y) hd (fun i y => add_nonneg (ho i y) (he i y))
      ex ζ hζ hdet hEx hmean'
  have exit0 : Tendsto (fun i => e i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => he i (y i)) (fun i => le_add_of_nonneg_left (ho i (y i)))
  have other0 : Tendsto (fun i => other i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => ho i (y i)) (fun i => le_add_of_nonneg_right (he i (y i)))
  exact ⟨y, B, V, ε, hε, hpol, hy, hy.mono (fun i hi => hex i (y i) hi.1),
    exit0, other0, g, hg, ρ, hρ⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionExpandedCenter
