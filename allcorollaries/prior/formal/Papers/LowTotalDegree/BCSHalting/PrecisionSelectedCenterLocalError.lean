module
public import Papers.LowTotalDegree.BCSHalting.PrecisionActionBoundary
import Mathlib.Tactic

/-! From the finite center boundary and detecting-mark hypotheses,
construct the compiled elementary action in the same detected corner. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterLocalError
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

theorem exists_action_with_small_polar_error (l : Filter ℕ)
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
      (V : ∀ i, Token n f w k i → CornerUnitary (cutProj (A i) (s i (y i))))
      (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧
      (∀ i a, ‖(topMeasurement n k N f w U i a : M i) * cutProj (A i) (s i (y i)) -
        (V i a).val‖ / Real.sqrt (cutProj (A i) (s i (y i))).trace.re ≤ ε i) ∧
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
  let q (i : ℕ) (y : Y i) := cutProj (A i) (s i y)
  have hpos (i : ℕ) (y : Y i) : 0 < (q i y).trace.re := by
    have hm := mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y)
    unfold mass at hm
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hh (Nat.cast_nonneg _))) hm
  let cost (i : ℕ) (y : Y i) := b i y ^ 2 / (q i y).trace.re
  have hcost0 (i : ℕ) (y : Y i) : 0 ≤ cost i y := div_nonneg (sq_nonneg _) (hpos i y).le
  have hcostMean : Tendsto (fun i => ∑ y, mass (q i y) * cost i y) l (𝓝 0) := by
    apply hB.congr'
    filter_upwards with i
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    unfold mass cost
    rw [Fintype.card_fin]
    field_simp [(hpos i y).ne']
  have hmean' : Tendsto (fun i => ∑ y, mass (q i y) * (other i y + cost i y)) l (𝓝 0) := by
    simpa only [mul_add, Finset.sum_add_distrib, add_zero, q] using hmean.add hcostMean
  obtain ⟨y, B, V, hy, htotal, hperturb, g, hg, ρ, hρ⟩ :=
    exists_selected_action n k N f w l Y hk hdepth h U hU q hp hn b hb hc d
      (fun i y => other i y + cost i y) hd (fun i y => add_nonneg (ho i y) (hcost0 i y))
      ex ζ hζ hdet hEx hmean' hB
  have hc0 : Tendsto (fun i => cost i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => hcost0 i (y i)) (fun i => le_add_of_nonneg_left (ho i (y i)))
  have ho0 : Tendsto (fun i => other i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => ho i (y i)) (fun i => le_add_of_nonneg_right (hcost0 i (y i)))
  refine ⟨y, B, V, fun i => Real.sqrt (cost i (y i)), ?_, ?_, hy, ho0, g, hg, ρ, hρ⟩
  · simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hc0)
  · intro i a
    apply (Real.le_sqrt (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hcost0 i (y i))).mpr
    rw [div_pow, Real.sq_sqrt (hpos i (y i)).le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hperturb i a) 2)
      (hpos i (y i)).le

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterLocalError
