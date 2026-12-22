module

public import Papers.LowTotalDegree.BCSHalting.EJElementaryVertex
public import Papers.LowTotalDegree.BCSHalting.EJKazhdanScalars
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness
import Mathlib.Tactic

/-! The exact reduction from the two outstanding analytic inputs
(the six-vertex movement estimate and the relative block estimate)
to the manuscript's movement bound for its actual finite generators.
Neither analytic input is asserted as a theorem here. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJDiagonalAssembly

open CorrectedCodeMatrixAction EJElementaryBlocks EJElementaryVertex
open EJKazhdanScalars HilbertSubgroupProjection MatrixMachineWitness

variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev SigmaIndex (I : Type) := {p : I × I // p.1 ≠ p.2} × Coefficient

def sigma (s : SigmaIndex I) : elementary I A :=
  root s.1.val.1 s.1.val.2 s.1.property
    (coeff (FreeAlgebra.ι (ZMod 2)) s.2)

def move (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (v : H) (g : elementary I A) : ℝ :=
  ‖U g v - v‖

private theorem move_mul_le (U : elementary I A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (g h : elementary I A) : move U v (g * h) ≤ move U v g + move U v h := by
  unfold move
  rw [act_mul]
  calc
    _ ≤ ‖U g (U h v) - U g v‖ + ‖U g v - v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map, add_comm]

variable (color : I → Fin 3) (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (v : H)

/-- Unproved six-vertex input to EJ equation (6.2), with the published
3/8 movement constant and the actual nilpotent vertex groups. -/
def VertexMovement : Prop :=
  ∃ (b c e : Fin 3), b ≠ c ∧ c ≠ e ∧ b ≠ e ∧
    ∃ g ∈ block color b c ⊔ block color c e, (3 / 8 : ℝ) * ‖v‖ ≤ move U v g

/-- Unproved relative input to EJ equation (6.2), with the exact
Proposition 6.1 factor and the actual four-letter coefficient set. -/
def RelativeMovement : Prop :=
  ∀ δ : ℝ, (∀ s : SigmaIndex I, move U v (sigma s) ≤ δ) →
    ∀ (b c : Fin 3), b ≠ c → ∀ g ∈ block color b c,
      move U v g ≤ relativeFactor (Fintype.card I) * δ

theorem root_block_movement (hcolor : Function.Surjective color)
    (hVertex : VertexMovement color U v) :
    ∃ b c : Fin 3, b ≠ c ∧ ∃ g ∈ block color b c, ‖v‖ / 8 ≤ move U v g := by
  obtain ⟨b, c, e, hbc, hce, hbe, g, hg, hm⟩ := hVertex
  obtain ⟨j, hj⟩ := hcolor c
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := vertex_factors color hbc hce hbe j hj g hg
  by_contra! h
  have hX := h b c hbc x hx
  have hY := h c e hce y hy
  have hZ := h b e hbe z hz
  have hxy := move_mul_le U v x y
  have hxyz := move_mul_le U v (x * y) z
  linarith only [hm, hX, hY, hZ, hxy, hxyz]

theorem finite_generators_movement (hcolor : Function.Surjective color)
    (hVertex : VertexMovement color U v) (hRel : RelativeMovement color U v) :
    ∃ s : SigmaIndex I, diagonalConstant (Fintype.card I) * ‖v‖ ≤ move U v (sigma s) := by
  classical
  obtain ⟨i, hi⟩ := hcolor (0 : Fin 3)
  obtain ⟨j, hj⟩ := hcolor (1 : Fin 3)
  have hij : i ≠ j := fun h => (by decide : (0 : Fin 3) ≠ 1) (hi.symm.trans (h ▸ hj))
  let s₀ : SigmaIndex I := (⟨(i, j), hij⟩, 0)
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (SigmaIndex I))
    (fun a => move U v (sigma a)) ⟨s₀, Finset.mem_univ _⟩
  obtain ⟨b, c, hbc, g, hg, hmove⟩ := root_block_movement color U v hcolor hVertex
  have hUpper := hRel _ (fun a => hs a (Finset.mem_univ _)) b c hbc g hg
  refine ⟨s, ?_⟩
  unfold diagonalConstant
  rw [one_div_mul_eq_div]
  have hP := relativeFactor_pos (Fintype.card I)
  apply (div_le_iff₀ (mul_pos (by norm_num) hP)).2
  linarith only [hmove, hUpper]

end Papers.LowTotalDegree.BCSHalting.EJDiagonalAssembly
