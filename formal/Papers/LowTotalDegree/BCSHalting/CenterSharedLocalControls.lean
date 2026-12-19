module
public import Papers.LowTotalDegree.BCSHalting.CenterSharedPolars
import Mathlib.Tactic

/-! Both local commutant estimates and the same polar edit have one
weighted vanishing budget, to be included before selecting a corner. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSharedLocalControls

open Matrix Filter Finset
open TracialMatrixQuotient UniformWordProjections CornerWordTransport
open BlockDiagonalGap CenterRankExpectationActual CenterRankClassAlgebra
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing ALTLazyOperatorBridge
open CenterSharedPolars PrecisionHBoundary Cslib.BitString
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

variable {S : Type} [Fintype S] [Nonempty S]
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ]
    Matrix (Fin (dim i)) (Fin (dim i)) ℂ)

set_option maxHeartbeats 1300000 in
-- Specialize the global estimates to a single fixed-generator polar table.
theorem exists_controls [NormOneClass (Op dim Ω)] [∀ i, NeZero (dim i)]
    (U : S → ALTTracialTransition.Units dim) (Q : ∀ i, Y i → M dim i)
    (hQ : ∀ i, Partition (Q i)) (hpos : ∀ i y, 0 < rank dim Q i y)
    (hMem : ∀ i y, Q i y ∈ rankAlgebra (n i) (r i) (T i))
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hgap : ∀ x, κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hModel : Model dim Ω n r T U) :
    let C := (4 * (Fintype.card S : ℝ) * κ)⁻¹
    ∃ (v : ∀ i, (s : S) → (y : Y i) → CornerUnitary (Q i y))
      (ρ : ∀ i, Y i → ℝ), (∀ i y, 0 ≤ ρ i y) ∧
      Tendsto (fun i => ∑ y, mass dim Q i y * ρ i y) Ω (𝓝 0) ∧
      (∀ i y (X : LocalContraction (Q i y)),
        ‖(X : M dim i) - E' dim n r T i X‖ ^ 2 / rank dim Q i y ≤
          C * (dirichlet (v i) y X / rank dim Q i y) + ρ i y) ∧
      (∀ i y (X : LocalContraction (Q i y)), E' dim n r T i X = (X : M dim i) →
        dirichlet (v i) y X / rank dim Q i y ≤ ρ i y) ∧
      ∀ i y s, ‖(U s i).val * Q i y - (v i s y).val‖ / Real.sqrt (rank dim Q i y) ≤
        Real.sqrt (ρ i y) := by
  intro C
  have hComm (σ : ∀ i, Y i → Bool) (g : S) :
      Commute (q dim Ω (unitaryMatrix dim (U g))) (q dim Ω (signedBlocks Q hQ σ)) := by
    apply (hModel _).2 ⟨_, ?_, rfl⟩ g
    intro i
    change weighted (Q i) (fun y => signVal (σ i y)) ∈ _
    unfold weighted
    apply Subalgebra.sum_mem
    intro y _
    rw [← Complex.coe_smul]
    exact (rankAlgebra (n i) (r i) (T i)).smul_mem (hMem i y) _
  obtain ⟨v, V, hV, hCost, hnon, hbudget, hEdit⟩ := exists_shared dim Ω U Q hQ hpos hComm
  obtain ⟨ρ₀, h₀, hlim, hnear, hrev⟩ :=
    exists_local_controls dim Ω n r T U Q hQ hMem v V hV hCost κ hκ hκ' hΩ hgap hModel
  let ρ (i : ℕ) (y : Y i) := ρ₀ i y + editSquared dim U Q v i y
  refine ⟨v, ρ, fun i y => add_nonneg (h₀ i y) (hnon i y), ?_, ?_, ?_, ?_⟩
  · simp only [ρ, mul_add, sum_add_distrib]
    simpa only [add_zero] using hlim.add hbudget
  · intro i y X
    exact (hnear i y (hpos i y) X).trans
      (add_le_add_right (le_add_of_nonneg_right (hnon i y)) _)
  · intro i y X hEX
    exact (hrev i y (hpos i y) X hEX).trans (le_add_of_nonneg_right (hnon i y))
  · intro i y s
    exact (hEdit i y s).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (h₀ i y)))

end Papers.LowTotalDegree.BCSHalting.CenterSharedLocalControls
