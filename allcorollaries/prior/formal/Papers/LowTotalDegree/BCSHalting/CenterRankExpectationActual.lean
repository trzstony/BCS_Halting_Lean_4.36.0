module
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationUniform
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLocalize
import Mathlib.Tactic

/-! The actual local commutant inequalities from an internal rank model,
the completed conjugation gap, and the global polar edit. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
open Matrix Filter TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open CenterRankExpectation CenterRankExpectationLimit CenterRankClassAlgebra
open CenterRankExpectationLocalize ALTContractionLift ALTTracialEnergy ALTTracialTransition
open ALTActualGapSmoothing ALTLazyOperatorBridge ALTNormalizedCoarea ALTSignedMatrixFamily
open ALTMatrixCoarea BlockDiagonalGap UniformWordProjections CornerWordTransport
open scoped Matrix.Norms.Frobenius Topology ComplexOrder BigOperators

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable {S : Type} [Fintype S] [Nonempty S]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
variable (U : S → ALTTracialTransition.Units dim)

def Model : Prop :=
  ∀ x : RingQuotient dim Ω,
    (∀ g, Commute (TracialMatrixQuotient.q dim Ω (unitaryMatrix dim (U g))) x) ↔
      ∃ Y : BSeq dim, (∀ i, Y.val i ∈ rankAlgebra (n i) (r i) (T i)) ∧
        TracialMatrixQuotient.q dim Ω Y = x

def E' (i : ℕ) : M dim i →ₗ[ℂ] M dim i := ambient (n i) (r i) (T i)

theorem normalized_sq (i : ℕ) (X : M dim i) : norm₂ dim i X ^ 2 = ‖X‖ ^ 2 / dim i := by
  rw [norm₂, div_pow, Real.sq_sqrt (by positivity)]

theorem exists_ambient_controls [NormOneClass (Op dim Ω)]
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hgap : ∀ x, κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hModel : Model dim Ω n r T U) :
    ∃ β : ℕ → ℝ, Tendsto β Ω (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      (∀ i X, Contraction X →
        ‖X - E' dim n r T i X‖ ^ 2 / dim i ≤
          (4 * (Fintype.card S : ℝ) * κ)⁻¹ * (energy (fun g => U g i) X / dim i) + β i) ∧
      ∀ i X, Contraction X → E' dim n r T i X = X →
        energy (fun g => U g i) X / dim i ≤ (4 * (Fintype.card S : ℝ)) * β i := by
  obtain ⟨β, hβ, hβ₀, h₁, h₂⟩ :=
    CenterRankExpectationUniform.exists_uniform dim Ω U (E' dim n r T)
      (fun i X => ambient_contraction (n i) (r i) (T i) X) κ hκ _
      (fun X => projection_of_internal dim Ω n r T U X
        (exists_bounded_projection dim Ω U κ hκ hκ' hΩ hgap X) hModel)
      hgap (energy_projection_zero dim Ω U)
  refine ⟨β, hβ, hβ₀, ?_, ?_⟩
  · intro i X hX
    have h := h₁ i X hX
    rw [normalized_sq, normalizedEnergy, denom, Fintype.card_fin] at h
    convert h using 1
    simp only [div_eq_mul_inv]
    simp only [_root_.mul_inv_rev]
    ring
  · intro i X hX hEX
    have h := h₂ i X hX hEX
    have hd : 0 < 4 * (Fintype.card S : ℝ) := by positivity
    unfold normalizedEnergy denom at h
    rw [Fintype.card_fin, show 4 * (Fintype.card S : ℝ) * dim i =
      (dim i : ℝ) * (4 * (Fintype.card S : ℝ)) by ring, ← div_div] at h
    exact ((div_le_iff₀ hd).mp h).trans_eq (mul_comm _ _)

theorem exists_local_controls [NormOneClass (Op dim Ω)] [∀ i, NeZero (dim i)]
    {Y : ℕ → Type} [∀ i, Fintype (Y i)]
    (q : ∀ i, Y i → M dim i) (hq : ∀ i, Partition (q i))
    (hMem : ∀ i y, q i y ∈ rankAlgebra (n i) (r i) (T i))
    (v : ∀ i, (s : S) → (y : Y i) → CornerUnitary (q i y))
    (V : S → ALTTracialTransition.Units dim)
    (hV : ∀ i s, (V s i : M dim i) = ∑ y, (v i s y).val)
    (hCost : Tendsto (fun i => cost (fun g => U g i) (fun g => V g i)) Ω (𝓝 0))
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hgap : ∀ x, κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hModel : Model dim Ω n r T U) :
    let C := (4 * (Fintype.card S : ℝ) * κ)⁻¹
    let rank (i : ℕ) (y : Y i) := (q i y).trace.re
    ∃ (ρ : ∀ i, Y i → ℝ), (∀ i y, 0 ≤ ρ i y) ∧
      Tendsto (fun i => ∑ y, (rank i y / dim i) * ρ i y) Ω (𝓝 0) ∧
      (∀ i y, 0 < rank i y → ∀ X : LocalContraction (q i y),
        ‖(X : M dim i) - E' dim n r T i X‖ ^ 2 / rank i y ≤
          C * (dirichlet (v i) y X / rank i y) + ρ i y) ∧
      ∀ i y, 0 < rank i y → ∀ X : LocalContraction (q i y),
        E' dim n r T i X = (X : M dim i) → dirichlet (v i) y X / rank i y ≤ ρ i y := by
  intro C rank
  obtain ⟨β, hβ, _, h₁, h₂⟩ := exists_ambient_controls dim Ω n r T U κ hκ hκ' hΩ hgap hModel
  let d : ℝ := 4 * (Fintype.card S : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLoc (i : ℕ) := localize_after_edit (n i) (r i) (T i) (hq i) (hMem i) (v i)
    (fun g => U g i) (fun g => V g i) (hV i) C (β i) (d * β i) hC
    (fun X hl _ => by simpa only [Fintype.card_fin, E', C] using h₁ i X hl)
    (fun X hl _ h => by simpa only [Fintype.card_fin, E', d] using h₂ i X hl h)
  simp only [Fintype.card_fin] at hLoc
  choose ρ hρ hβρ hnear hrev using hLoc
  refine ⟨ρ, hρ, ?_, hnear, hrev⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => Finset.sum_nonneg fun y _ =>
      mul_nonneg (div_nonneg (Complex.nonneg_iff.mp ((hq i).pos y).trace_nonneg).1 (by positivity))
        (hρ i y)) hβρ
  simpa only [mul_zero, add_zero] using
    (hβ.add (hCost.const_mul C)).add ((hβ.const_mul d).add hCost)

omit [Nonempty S] in
theorem polar_cost_tendsto (V : S → ALTTracialTransition.Units dim)
    (b : S → ℕ → ℝ) (hb : ∀ s, Tendsto (b s) Ω (𝓝 0))
    (hedit : ∀ i s, SlofstraSixRows.hsDistance (U s i) (V s i) ^ 2 ≤ b s i) :
    Tendsto (fun i => cost (fun g => U g i) (fun g => V g i)) Ω (𝓝 0) := by
  have hs (s : S) : Tendsto (fun i => SlofstraSixRows.hsDistance (U s i) (V s i)) Ω (𝓝 0) := by
    have h := (hb s).sqrt
    rw [Real.sqrt_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · intro i
      exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    · intro i
      exact Real.le_sqrt_of_sq_le (hedit i s)
  simpa only [cost, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum Finset.univ (fun s (_ : s ∈ Finset.univ) => hs s)).const_mul 8

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
