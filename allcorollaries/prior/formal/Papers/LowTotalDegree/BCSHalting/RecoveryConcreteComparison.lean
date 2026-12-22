module

public import Papers.LowTotalDegree.BCSHalting.RecoveryProjectivePair
public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier
import Mathlib.Tactic

/-! Insert the public equations and untagged variable names of the actual
comparison sampler into the original-space decoding proof. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryConcreteComparison

open Matrix Finset Cslib.Quantum
open ConcreteComparisonVerifier ThreeVariableVerifierCore SampledComparisonGame
open RecoveryDistance RecoveryComparison RecoveryReadout RecoveryProjectivePair
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F X Y ι κ : Type}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {k : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

abbrev Mask (D : AffineGameReuse.Data X Y k) (x : X) :=
  RecoveryMaskMarginals.Masks F (Fin (D.width x)) (Fin k)

/-- Our per-pair proof uses the unpadded h-mask, as does the public experiment
after applying the exact sampler identity. -/
noncomputable def equation (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) : Equation (Variable (F := F) D) :=
  actualRow D (m.1, m.2.1) x y m.2.2.2 m.2.2.1

/-- Read a checked position from the repaired version of one row answer. -/
noncomputable def repairedSlot (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) (i : Fin 3) (a : Answer) : Bool :=
  responseAtSlot (repairThreeAnswer (equation D x y m).2 a) i

omit [Fintype F] [DecidableEq F] in
/-- Repairing an invalid answer before reading a slot only helps the check. -/
theorem repaired_loss_le_original {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ)
    (x : X) (y : Y) (m : Mask (F := F) D x) (i : Fin 3) :
    disagree ρ (M (equation D x y m)) (N ((equation D x y m).1 i))
      (repairedSlot D x y m i) id ≤
      prob ρ (M (equation D x y m)) (N ((equation D x y m).1 i))
        (fun a b => ¬ (parity3 a = (equation D x y m).2 ∧ responseAtSlot a i = b)) := by
  apply prob_mono hρ
  intro a b hm hg
  exact hm (by simpa only [repairedSlot, repairThreeAnswer_eq_of_legal hg.1, id_eq] using hg.2)

noncomputable def unrepaired (ρ : Density)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ)
    (x : X) (y : Y) (i : Fin 3) : ℝ :=
  𝔼 m : Mask (F := F) D x,
    prob ρ (M (equation D x y m)) (N ((equation D x y m).1 i))
      (fun a b => ¬ (parity3 a = (equation D x y m).2 ∧ responseAtSlot a i = b))

theorem unrepaired_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ)
    (x : X) (y : Y) (i : Fin 3) :
    0 ≤ unrepaired ρ D M N x y i := by
  simp only [unrepaired, RecoveryMaskMarginals.expect_eq_inv_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => prob_nonneg hρ _ _ _)

omit [Fintype F] [DecidableEq F] in
theorem slot_repair_parity (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) (a : Answer) :
    repairedSlot D x y m 2 a =
      (traceBit m.1.val (m.2.2.1 ⬝ᵥ fun i => algebraMap (ZMod 2) F (D.offset x y i)) ^^
        (repairedSlot D x y m 0 a ^^ repairedSlot D x y m 1 a)) := by
  have h : (equation D x y m).2 =
      traceBit m.1.val (m.2.2.1 ⬝ᵥ fun i => algebraMap (ZMod 2) F (D.offset x y i)) :=
    rhs_trace _ _ _
  rcases a with ⟨a₀, a₁, a₂⟩
  change ((a₀ ^^ a₁) ^^ (equation D x y m).2) =
    (traceBit m.1.val (m.2.2.1 ⬝ᵥ fun i => algebraMap (ZMod 2) F (D.offset x y i)) ^^
      (a₀ ^^ a₁))
  rw [h, Bool.xor_comm]

omit [Fintype F] [DecidableEq F] in
theorem equation_slot0 (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) :
    (equation D x y m).1 0 = left D x m.2.2.2 m.2.1 m.1 := by
  simp only [equation, actualRow, ↓reduceIte]

omit [Fintype F] [DecidableEq F] in
theorem equation_slot1 (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) :
    (equation D x y m).1 1 =
      left D x (m.2.2.2 + (originalLinear D x y)ᵀ *ᵥ m.2.2.1) (m.2.1 + 1) m.1 := by
  simp only [equation, actualRow, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]

omit [Fintype F] [DecidableEq F] in
theorem equation_slot2 (D : AffineGameReuse.Data X Y k)
    (x : X) (y : Y) (m : Mask (F := F) D x) :
    (equation D x y m).1 2 = right D y m.2.2.1 m.1 := by
  simp only [equation, actualRow, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

/-- Per-pair three-slot rejection in the original, unrepaired strategy. -/
noncomputable def compLoss (ρ : Density)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ) (x : X) (y : Y) : ℝ :=
  (unrepaired ρ D M N x y 0 + unrepaired ρ D M N x y 1 + unrepaired ρ D M N x y 2) / 3

variable {A B : Type} [Fintype A] [Fintype B]

/-- Plug the actual equations and variable names into the recovered field
coefficient comparison at an arbitrary pair of questions. -/
theorem same_state_field_pair {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ) (x : X) (y : Y)
    (Ax : POVM A ι) (Dx : POVM A κ) (Ay : POVM B ι) (Dy : POVM B κ)
    (f : A → LeftCoeffs F (Fin (D.width x))) (g : B → RightCoeffs F (Fin k))
    {errX errY : ℝ}
    (hx : prob ρ Ax Dx (· ≠ ·) ≤ errX) (hy : prob ρ Ay Dy (· ≠ ·) ≤ errY)
    (hxPred : (𝔼 r : TraceIndex F, 𝔼 t : F, 𝔼 h : Fin (D.width x) → F,
      disagree ρ Ax (N (left D x h t r)) (fun a => left_trace r.val h t (f a)) id) ≤ errX)
    (hyPred : (𝔼 r : TraceIndex F, 𝔼 s : Fin k → F,
      disagree ρ Ay (N (right D y s r)) (fun a => right_trace r.val s (g a)) id) ≤ errY) :
    prob ρ Ax Dy (fun a b =>
      (g b).1 ≠ originalLinear D x y *ᵥ (f a).1 +
        (fun i => algebraMap (ZMod 2) F (D.offset x y i))) ≤
      10 * (13 * errX + 2 * errY + 9 * compLoss ρ D M N x y) := by
  have hf := field_comparison hρ Ax Dx Ay Dy f g (originalLinear D x y)
    (fun i => algebraMap (ZMod 2) F (D.offset x y i))
    (fun h t r => N (left D x h t r)) (fun s r => N (right D y s r))
    (fun m => M (equation D x y m))
    (fun m => repairedSlot D x y m 0) (fun m => repairedSlot D x y m 1)
    (fun m => repairedSlot D x y m 2) (slot_repair_parity D x y) hx hy hxPred hyPred
  have hi (i : Fin 3) :
      (𝔼 m : Mask (F := F) D x,
        disagree ρ (M (equation D x y m)) (N ((equation D x y m).1 i))
          (repairedSlot D x y m i) id) ≤ unrepaired ρ D M N x y i := by
    simp only [unrepaired, ← RecoveryMaskMarginals.avg_eq_expect]
    exact avg_mono RecoveryMaskMarginals.uWeight_nonneg fun m =>
      repaired_loss_le_original hρ D M N x y m i
  have h₀ := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  rw [compLoss]
  simp only [equation_slot0, equation_slot1, equation_slot2] at h₀ h₁ h₂
  linarith only [hf, h₀, h₁, h₂]

end Papers.LowTotalDegree.BCSHalting.RecoveryConcreteComparison
