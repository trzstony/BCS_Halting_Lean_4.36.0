module

public import Papers.LowTotalDegree.BCSHalting.RecoveryConcreteComparison
public import Papers.LowTotalDegree.BCSHalting.RecoveryWeights
import Mathlib.Tactic

/-! Assemble the recovery on one original density matrix. Once the local
decoder bounds have been established for each public question, this turns
them into the 52000 B η bound on an original-space projective strategy. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryFinal

open Finset Matrix Cslib.Quantum StrategyMatrix
open ThreeVariableVerifierCore SampledComparisonGame ConcreteComparisonVerifier
open RecoveryReadout RecoveryConcreteComparison RecoveryComparison RecoveryWeights
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F X Y ι κ : Type}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Bit" => ZMod 2

/-- Real expectation over the repeated game's question law. -/
noncomputable def averagePairs (D : AffineGameReuse.Data X Y k) (f : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, (D.weight x y : ℝ) * f x y

theorem averagePairs_mono (D : AffineGameReuse.Data X Y k) {f g : X → Y → ℝ}
    (h : ∀ x y, f x y ≤ g x y) : averagePairs D f ≤ averagePairs D g := by
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y)
    (by exact_mod_cast D.nonnegative x y)

theorem averagePairs_add (D : AffineGameReuse.Data X Y k) (f g : X → Y → ℝ) :
    averagePairs D (fun x y => f x y + g x y) = averagePairs D f + averagePairs D g := by
  simp only [averagePairs, mul_add, sum_add_distrib]

theorem averagePairs_mul (D : AffineGameReuse.Data X Y k) (f : X → Y → ℝ) (c : ℝ) :
    averagePairs D (fun x y => c * f x y) = c * averagePairs D f := by
  simp only [averagePairs, mul_left_comm (D.weight _ _ : ℝ) c, ← mul_sum]

/-- Left local projective measurements, chosen from the local experiment and
therefore independent of y and all comparison masks. -/
structure LeftLocal (ρ : Density) (D : AffineGameReuse.Data X Y k)
    (N : Variable (F := F) D → POVM Bool κ) (δ : X → ℝ) (K : ℝ) where
  alice : ∀ x, POVM (LeftCoeffs F (Fin (D.width x))) ι
  bob : ∀ x, POVM (LeftCoeffs F (Fin (D.width x))) κ
  alice_projective : ∀ x, EndToEnd.IsProjPOVM (alice x)
  bob_projective : ∀ x, EndToEnd.IsProjPOVM (bob x)
  agree : ∀ x, prob ρ (alice x) (bob x) (· ≠ ·) ≤ K * δ x
  predicts : ∀ x, (𝔼 r : TraceIndex F, 𝔼 t : F, 𝔼 h : Fin (D.width x) → F,
    disagree ρ (alice x) (N (left D x h t r)) (left_trace r.val h t) id) ≤ K * δ x

/-- Right local projective measurements, chosen without seeing x. -/
structure RightLocal (ρ : Density) (D : AffineGameReuse.Data X Y k)
    (N : Variable (F := F) D → POVM Bool κ) (δ : Y → ℝ) (K : ℝ) where
  alice : Y → POVM (RightCoeffs F (Fin k)) ι
  bob : Y → POVM (RightCoeffs F (Fin k)) κ
  alice_projective : ∀ y, EndToEnd.IsProjPOVM (alice y)
  bob_projective : ∀ y, EndToEnd.IsProjPOVM (bob y)
  agree : ∀ y, prob ρ (alice y) (bob y) (· ≠ ·) ≤ K * δ y
  predicts : ∀ y, (𝔼 r : TraceIndex F, 𝔼 s : Fin k → F,
    disagree ρ (alice y) (N (right D y s r)) (right_trace r.val s) id) ≤ K * δ y

/-- Recovery on the original spaces, stated with the exact operational
local and comparison loss. The result is conditional only on obtaining the
local projective measurements and their local, pre-neighbor prediction bounds. -/
theorem same_state_recovered {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ) (δx : X → ℝ) (δy : Y → ℝ)
    {K η : ℝ} (hK : 1 ≤ K) (hδy : ∀ y, 0 ≤ δy y)
    (P : LeftLocal ρ D N δx K) (Q : RightLocal ρ D N δy K)
    (hη : newLoss (averagePairs D (fun x _ => δx x)) (averagePairs D (fun _ y => δy y))
      (averagePairs D (compLoss ρ D M N)) ≤ η) :
    ∃ (E : ∀ x, POVM (Fin (D.width x) → Bit) ι) (H : Y → POVM (Fin k → Bit) κ),
      (∀ x, EndToEnd.IsProjPOVM (E x)) ∧ (∀ y, EndToEnd.IsProjPOVM (H y)) ∧
      averagePairs D (fun x y => prob ρ (E x) (H y)
        (fun a b => b ≠ D.linear x y *ᵥ a + D.offset x y)) ≤ 52000 * K * η := by
  obtain ⟨φ, hφ⟩ := exists_readout (F := F)
  let E x := mapOutcome (fun (a : LeftCoeffs F (Fin (D.width x))) (i : Fin (D.width x)) =>
    φ (a.1 i)) (P.alice x)
  let H y := mapOutcome (fun (b : RightCoeffs F (Fin k)) (i : Fin k) =>
    φ (b.1 i)) (Q.bob y)
  refine ⟨E, H, fun x => mapOutcome_isProj _ _ (P.alice_projective x),
    fun y => mapOutcome_isProj _ _ (Q.bob_projective y), ?_⟩
  have hlink (x : X) (y : Y) :
      prob ρ (E x) (H y) (fun a b => b ≠ D.linear x y *ᵥ a + D.offset x y) ≤
        10 * (13 * (K * δx x) + 2 * (K * δy y) + 9 * compLoss ρ D M N x y) := by
    have hg := grouped_coefficients hρ φ hφ (P.alice x) (Q.bob y)
      (P.alice_projective x) (Q.bob_projective y) Prod.fst Prod.fst (D.linear x y) (D.offset x y)
    exact hg.2.2.trans (same_state_field_pair hρ D M N x y (P.alice x) (P.bob x)
      (Q.alice y) (Q.bob y) id id (P.agree x) (Q.agree y) (P.predicts x) (Q.predicts y))
  have hl := averagePairs_mono D hlink
  simp only [averagePairs_add, averagePairs_mul] at hl
  have hyNonnegative : 0 ≤ averagePairs D (fun _ y => δy y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (by exact_mod_cast D.nonnegative x y) (hδy y)
  have hcNonnegative : 0 ≤ averagePairs D (compLoss ρ D M N) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
      (by exact_mod_cast D.nonnegative x y)
      (by unfold compLoss; linarith only [unrepaired_nonneg hρ D M N x y 0,
        unrepaired_nonneg hρ D M N x y 1, unrepaired_nonneg hρ D M N x y 2])
  apply rejected_le_new hyNonnegative hcNonnegative hK hη
  linarith only [hl]

end Papers.LowTotalDegree.BCSHalting.RecoveryFinal
