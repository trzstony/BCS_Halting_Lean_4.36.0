module
public import Papers.LowTotalDegree.BCSHalting.PrecisionWorstWords
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
import Mathlib.Tactic

/-! Vanishing boundary of the actual center walk supplies the uniform
polar-word envelope for the exact compiled multiplication table. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionActionBoundary
open Matrix Filter Finset
open MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionTransvectionLists PrecisionCompiledConsequences
open PrecisionWorstWords PrecisionPolarAction PrecisionTableAction
open CenterSignRounding CenterMarkovBoundary UniformWordProjections
open MatrixSOSEffectiveCertificate PrimitiveGaussianCodes
open FourRelatorCompiler (Generator)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ} {N k : ℕ → ℕ} {J Y : ℕ → Type}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)]
  [∀ i, Nonempty (Fin (N i))]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

omit [∀ i, Nonempty (Fin (N i))] in
theorem gen_energy_eq (i : ℕ) (A : Atoms (J i) (Fin (N i)))
    (U : Letter (n + 1) → unitary (M i)) (s : Y i → J i → Bool) :
    (∑ j : Fin (generators (n + 1)).length, ∑ y,
      commutatorNorm (generatorMeasured U j) (cutProj A (s y)) ^ 2) =
      4 * ((generators (n + 1)).length : ℝ) *
        ∑ y, WeightedCutBoundary.boundary
          (CenterMarkovNormalized.w A (generatorMeasured U)) (s y) := by
  rw [CenterMarkovNormalized.aggregate_commutator]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    commutatorNorm, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases hn : (generators (n + 1)).length = 0
  · simp [hn]
  · have hc : ((generators (n + 1)).length : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem exists_worst_envelope_from_boundary (l : Filter ℕ)
    (f : ℕ → Fin 4 → RelatorExpr Generator) (w : ℕ → RelatorExpr Generator)
    (hk : ∀ i, 0 < k i) (hdepth : Tendsto k l atTop) (h : Bounds n)
    (U : (i : ℕ) → Letter (n + 1) → unitary (M i))
    (hU : ∀ i, Passes (hk i) (setup n (k i) (f i) (w i)) h (U i))
    (A : ∀ i, Atoms (J i) (Fin (N i))) (s : (i : ℕ) → Y i → J i → Bool)
    (hp : ∀ i, Partition (fun y => cutProj (A i) (s i y)))
    (hboundary : Tendsto (fun i => ∑ y, WeightedCutBoundary.boundary
      (CenterMarkovNormalized.w (A i) (generatorMeasured (U i))) (s i y)) l (𝓝 0)) :
    ∃ b : (i : ℕ) → Y i → ℝ,
      (∀ i y, 0 ≤ b i y) ∧
      (∀ i y a, ‖(topMeasurement n k N f w U i a : M i) * cutProj (A i) (s i y) -
        cutProj (A i) (s i y) * (topMeasurement n k N f w U i a : M i)‖ ≤ b i y) ∧
      Tendsto (fun i => (∑ y, b i y ^ 2) / (N i : ℝ)) l (𝓝 0) := by
  have hb (i : ℕ) := worst_top_bound n (k i) (f i) (w i) (hk i) h (U i) (hU i)
    (fun y => cutProj (A i) (s i y)) (hp i)
  choose b hb0 hb1 hb2 using hb
  refine ⟨b, hb0, fun i y a => hb1 i y a.val a.property, ?_⟩
  have hzero : Tendsto (fun i => 1 / (k i : ℝ)) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hdepth) :
        Tendsto ((fun x : ℝ => x⁻¹) ∘ (fun i => (k i : ℝ))) l (𝓝 0))
  let C : ℝ := (ratValue h.Cₚ : ℝ) * (4 * ((generators (n + 1)).length : ℝ))
  have ht := (hboundary.const_mul C).add hzero
  simp only [mul_zero, add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => by positivity)
  intro i
  simpa only [Fintype.card_fin, gen_energy_eq i, ← mul_assoc, C] using hb2 i

end Papers.LowTotalDegree.BCSHalting.PrecisionActionBoundary
