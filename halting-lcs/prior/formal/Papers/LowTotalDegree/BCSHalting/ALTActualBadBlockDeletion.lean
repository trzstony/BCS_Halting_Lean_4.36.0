module

public import Papers.LowTotalDegree.BCSHalting.ALTActualMatchingDeletion
public import Papers.LowTotalDegree.BCSHalting.ALTActualAllBadEdges
public import Papers.LowTotalDegree.BCSHalting.ALTBlockSmoothingProperties
import Mathlib.Tactic

/-! The actual finite bad-block removal at ALT (5.5), with the exact
64 δ²/ρ⁶ budget and no bound on the number of physical blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualBadBlockDeletion

open Matrix Finset Round UniformWordProjections ALTSignedMatrixFamily
open ALTFiniteExpandingPartition ALTMatrixSmoothing ALTBlockSmoothingProperties
open ALTActualMatchingDeletion ALTActualAllBadEdges
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k] [Nonempty d]
local notation "M" => Matrix d d ℂ

def BadEigenvalue (U : k → unitary M) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
    (N : ℕ) (ρ : ℝ) (i j : Fin D.kept ⊕ Fin D.discarded) : Prop :=
  i ≠ j ∧ ∃ v : M, v ≠ 0 ∧ D.block i * v = v ∧ v * D.block j = v ∧
    ‖v‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ) ∧
      ∃ lam : ℝ, ρ < |lam| ∧ ρ < 1 - lam ∧ (transition D.units ^ N) v = lam • v

theorem actual_bad_block_deletion (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (N : ℕ) (ρ δ : ℝ) (hρ : 0 < ρ)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 2 / 2)
    (hDef : ∀ X : M, Contraction X →
      ‖(transition D.units ^ N) ((transition D.units ^ N) X) - (transition D.units ^ N) X‖ ^ 2 ≤
        (Fintype.card d : ℝ) * δ ^ 2) :
    ∃ deleted : Finset (Fin D.kept ⊕ Fin D.discarded),
      (∑ i ∈ deleted, ((D.block i).rank : ℝ)) / Fintype.card d ≤ 64 * δ ^ 2 / ρ ^ 6 ∧
      ∀ i j, BadEigenvalue U gap edit D N ρ i j → i ∈ deleted ∨ j ∈ deleted := by
  let F := transition D.units ^ N
  let K := F * F - F
  let α := ρ ^ 6 / 32
  let β := (Fintype.card d : ℝ) * δ ^ 2
  let Bad := BadEigenvalue U gap edit D N ρ
  let w (i : Fin D.kept ⊕ Fin D.discarded) := ((D.block i).rank : ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hP : Partition D.block :=
    ⟨fun j => (D.block_projection j).posSemidef, fun j => (D.block_projection j).2,
      D.block_orthogonal, D.block_sum⟩
  have hK (i j) (X : M) : K (D.block i * X * D.block j) = D.block i * K X * D.block j := by
    change F (F (D.block i * X * D.block j)) - F (D.block i * X * D.block j) =
      D.block i * (F (F X) - F X) * D.block j
    have h (Y : M) : F (D.block i * Y * D.block j) = D.block i * F Y * D.block j :=
      exact_rectangle_power U gap edit D N i j Y
    rw [h X, h (F X), Matrix.mul_sub, Matrix.sub_mul]
  have hNorm (X : M) (hX : Contraction X) : ‖K X‖ ^ 2 ≤ β := hDef X hX
  have hWitness (i j) (hB : Bad i j) : ∃ X : M,
      Contraction X ∧ D.block i * X = X ∧ X * D.block j = X ∧
      α * max (w i) (w j) ≤ ‖K X‖ ^ 2 := by
    obtain ⟨_, v, hv, hl, hr, hvnorm, lam, hLam, hOne, hEig⟩ := hB
    have hi : D.block i ≠ 0 := by intro h; rw [h, Matrix.zero_mul] at hl; exact hv hl.symm
    have hj : D.block j ≠ 0 := by intro h; rw [h, Matrix.mul_zero] at hr; exact hv hr.symm
    have hL2 : ρ ^ 2 ≤ lam ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hρ.le hLam.le 2
    have hH : lam ^ 2 / 2 ≤ lam ^ 2 - Real.sqrt ((1 - gap) ^ N) := by
      linarith only [hL2, hσ]
    obtain ⟨B, hC, hlB, hrB, hE⟩ := actual_bad_eigen_both_orientations U gap edit hgap D i j
      hi hj N v hv hl hr hvnorm lam ρ hρ hLam.le hOne.le hH hEig
    refine ⟨B, hC, hlB, hrB, ?_⟩
    change α * max (w i) (w j) ≤ ‖F (F B) - F B‖ ^ 2
    refine le_trans ?_ hE
    dsimp [α, w]
    rw [Nat.cast_max]
    ring_nf; exact le_rfl
  obtain ⟨deleted, hB, hHits⟩ :=
    delete_bad_edges D.block hP Bad (fun i h => h.1 rfl) K w α β hα hK hNorm hWitness
  refine ⟨deleted, ?_, hHits⟩
  have hd : (0 : ℝ) < Fintype.card d := by positivity
  have hr : (0 : ℝ) < ρ ^ 6 := by positivity
  change (∑ i ∈ deleted, w i) / Fintype.card d ≤ _
  calc
    _ ≤ (2 * β / α) / Fintype.card d := div_le_div_of_nonneg_right hB hd.le
    _ = _ := by dsimp [β, α]; field_simp; ring

end Papers.LowTotalDegree.BCSHalting.ALTActualBadBlockDeletion
