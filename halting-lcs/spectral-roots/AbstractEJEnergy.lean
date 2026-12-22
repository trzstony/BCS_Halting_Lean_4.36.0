import AbstractEJFixedFields
import Papers.LowTotalDegree.BCSHalting.EJVertexResidual
import Mathlib.Tactic

/-! Edge-energy sums for the concrete EJ graph, including the
global form of Claim 5.7(a) and the local angle contributions
summed over the four edges incident at each vertex. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractEJEnergy

open Papers.LowTotalDegree.BCSHalting
open RootSystem

open AbstractEJGraph EJGraphSix EJGraphCompression AbstractEJFixedFields
open AbstractEJRootBlocks HilbertSubgroupProjection
open scoped BigOperators InnerProductSpace

def shortSum (F : Vert → Vert → ℝ) (i : Vert) : ℝ := F i (shortA i) + F i (shortB i)
def longSum (F : Vert → Vert → ℝ) (i : Vert) : ℝ := F i (longA i) + F i (longB i)
def outSum (F : Vert → Vert → ℝ) (i : Vert) : ℝ := shortSum F i + longSum F i

theorem long_triangle_count (F : Vert → Vert → ℝ) :
    (∑ i : Vert, (F (shortA i) (shortB i) + F (shortB i) (shortA i))) = ∑ i, longSum F i := by
  simp [Fin.sum_univ_succ, longSum, shortA, shortB, longA, longB]
  ring

theorem outSum_eq_adj (F : Vert → Vert → ℝ) (i : Vert) :
    outSum F i = ∑ j : Vert, if Adj i j then F i j else 0 := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ, outSum, shortSum, longSum, shortA, shortB, longA, longB, Adj,
      opposite] <;> ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem energy_eq_outgoing (f : Fields H) :
    energy (WithLp.ofLp f) = (1 / 2 : ℝ) * ∑ i, outSum (fun i j => ‖diff f i j‖ ^ 2) i := by
  simp only [energy, outSum_eq_adj, diff]

omit [CompleteSpace H] in
theorem laplacian_eq_outgoing (f : Fields H) (i : Vert) :
    laplacian (WithLp.ofLp f) i =
      diff f i (shortA i) + diff f i (shortB i) + diff f i (longA i) + diff f i (longB i) := by
  fin_cases i <;>
    simp [laplacian, diff, Fin.sum_univ_succ, Adj, opposite, shortA, shortB, longA, longB] <;>
    module

variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G] [CharP A 2]
variable (color : I → Fin 3) (U : G →* H ≃ₗᵢ[ℝ] H)

def rootEnergy (f : Fields H) : ℝ := (1 / 2 : ℝ) *
  ∑ i, longSum (fun i j => ‖(fixed U (center (A := A) color i))ᗮ.starProjection (diff f i j)‖ ^ 2) i

def vertexEnergy (f : Fields H) : ℝ := (1 / 2 : ℝ) *
  ∑ i, outSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i

def vertexResidual (f : Fields H) : ℝ :=
  ∑ i, ‖(fixed U (vertex (A := A) color i))ᗮ.starProjection (laplacian (WithLp.ofLp f) i)‖ ^ 2

omit [CharP A 2] in
theorem rootEnergy_nonneg (f : Fields H) : 0 ≤ rootEnergy (A := A) color U f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem triangle_energy (hSurj : Function.Surjective color) (f : Fields H)
    (hf : f ∈ closedFields (A := A) color U) (i : Vert) :
    shortSum (fun i j => ‖diff f i j‖ ^ 2) i + 2 * ‖diff f (shortA i) (shortB i)‖ ^ 2 ≤
      5 * shortSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i +
      3 * (‖(fixed U (center (A := A) color (shortA i)))ᗮ.starProjection
        (diff f (shortA i) (shortB i))‖ ^ 2 +
      ‖(fixed U (center (A := A) color (shortB i)))ᗮ.starProjection
        (diff f (shortB i) (shortA i))‖ ^ 2) := by
  have ha := shortA_fixed (A := A) color U hSurj f hf i
  have hb := shortB_fixed (A := A) color U hSurj f hf i
  have hc₁ : center (G := G) (A := A) color (shortA i) = left (A := A) color i := by fin_cases i <;> rfl
  have hc₂ : center (G := G) (A := A) color (shortB i) = right (A := A) color i := by fin_cases i <;> rfl
  have hd : -diff f i (shortA i) + diff f i (shortB i) = diff f (shortA i) (shortB i) := by
    unfold diff
    abel
  have he : diff f (shortB i) (shortA i) = -diff f (shortA i) (shortB i) := by
    unfold diff
    rw [neg_sub]
  have h := EJGraphTriangle.triangle_energy_bound U (left (A := A) color i) (right (A := A) color i) (center (A := A) color i)
    (center_le_vertex (A := A) color hSurj i)
    (block_normalizes_neighbor_center (A := A) color (row_ne_mid i) (mid_ne_col i) (row_ne_col i))
    (block_normalizes_neighbor_center_reverse (A := A) color (row_ne_mid i) (mid_ne_col i) (row_ne_col i))
    (block_normalizes_of_separated (A := A) color (row_ne_col i).symm (row_ne_mid i).symm)
    (block_normalizes_of_separated (A := A) color (mid_ne_col i).symm (row_ne_col i).symm)
    (-diff f i (shortA i)) (diff f i (shortB i)) (neg_mem ha) hb
  rw [hd, map_neg, norm_neg, norm_neg] at h
  rw [shortSum, shortSum, hc₁, hc₂, he, map_neg, norm_neg]
  exact h

theorem triangle_total (hSurj : Function.Surjective color) (f : Fields H)
    (hf : f ∈ closedFields (A := A) color U) :
    energy (WithLp.ofLp f) ≤ 3 * rootEnergy (A := A) color U f + 5 * vertexEnergy (A := A) color U f := by
  have hh := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset Vert)) =>
    triangle_energy (A := A) color U hSurj f hf i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hl := long_triangle_count (fun i j =>
    ‖(fixed U (center (A := A) color i))ᗮ.starProjection (diff f i j)‖ ^ 2)
  rw [Finset.sum_add_distrib] at hl
  rw [hl] at hh
  have he := energy_triangle_count (WithLp.ofLp f)
  change 2 * energy (WithLp.ofLp f) =
    ∑ i, (shortSum (fun i j => ‖diff f i j‖ ^ 2) i +
      2 * ‖diff f (shortA i) (shortB i)‖ ^ 2) at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  rw [← he] at hh
  have hf' : (∑ i, shortSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i) ≤
      ∑ i, outSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i := by
    apply Finset.sum_le_sum
    intro i _
    apply le_add_of_nonneg_right
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold rootEnergy vertexEnergy
  linarith only [hh, hf']

theorem residual_total (hSurj : Function.Surjective color) (f : Fields H)
    (hf : f ∈ closedFields (A := A) color U) :
    vertexResidual (A := A) color U f ≤ 4 * energy (WithLp.ofLp f) -
      (2 - Real.sqrt 2) * rootEnergy (A := A) color U f - 4 * vertexEnergy (A := A) color U f := by
  have h (i : Vert) := EJVertexResidual.four_edge_residual U
    (left (A := A) color i) (right (A := A) color i) (center (A := A) color i)
    (center_le_vertex (A := A) color hSurj i)
    (block_normalizes_neighbor_center (A := A) color (row_ne_mid i) (mid_ne_col i) (row_ne_col i))
    (block_normalizes_of_separated (A := A) color (row_ne_mid i).symm (row_ne_col i).symm)
    (block_normalizes_of_separated (A := A) color (row_ne_col i).symm (mid_ne_col i).symm)
    (by
      obtain ⟨j, hj⟩ := hSurj (midColor i)
      exact vertex_projection_bound (A := A) color U (row_ne_mid i) (mid_ne_col i) (row_ne_col i) j hj)
    (diff f i (shortA i)) (diff f i (shortB i)) (diff f i (longA i)) (diff f i (longB i))
    (shortA_fixed (A := A) color U hSurj f hf i) (shortB_fixed (A := A) color U hSurj f hf i)
    (longA_fixed (A := A) color U f hf i) (longB_fixed (A := A) color U f hf i)
  have hg (i : Vert) :
      ‖(fixed U (vertex (A := A) color i))ᗮ.starProjection (laplacian (WithLp.ofLp f) i)‖ ^ 2 ≤
        2 * outSum (fun i j => ‖diff f i j‖ ^ 2) i -
        (1 - 1 / Real.sqrt 2) * longSum (fun i j =>
          ‖(fixed U (center (A := A) color i))ᗮ.starProjection (diff f i j)‖ ^ 2) i -
        2 * outSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i := by
    rw [laplacian_eq_outgoing, outSum, outSum, shortSum, longSum, shortSum, longSum, longSum]
    unfold vertex
    linarith only [h i]
  have hh := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset Vert)) => hg i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  have hS : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp [ne_of_gt hpos]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold vertexResidual rootEnergy vertexEnergy
  rw [energy_eq_outgoing, ← hS]
  linarith only [hh]

end HaltingLCS.SpectralRoots.AbstractEJEnergy
