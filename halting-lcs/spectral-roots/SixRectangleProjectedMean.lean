import AbstractEJRectangleGap
import CommutingInvolutionGap
import SixRectangleAngle
import Mathlib.Tactic

/-! Grouping a rectangle
by columns before invoking the 1/8 gap gives the manuscript’s 16k/√m. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection FixedSpanAngleAveraging WeightedHilbertAngles UniformTupleCollisions
open Finset
open scoped BigOperators

variable {X K A G : Type} {H : Type*} [Fintype X] [Fintype K]
variable [Fintype (K ↪ X)] [Nonempty (K ↪ X)]
variable [Ring A] [CharP A 2] [Group G] [RootSystem X A G]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open Classical in
/-- One whole-rectangle movement uses the column displacements in
quadrature. The geometric interface specifies the actual product
decomposition and exactly which tuples each column fixes. -/
theorem projected_mean_le_six_rectangle (color : X → Fin 3) (hSurj : Function.Surjective color)
    (U : G →* H ≃ₗᵢ[ℝ] H)
    (v : (K ↪ X) → H) (hNorm : ∀ f, ‖v f‖ ≤ 1)
    (Q : H →L[ℝ] H) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hQComm : ∀ g x, U g (Q x) = Q (U g x))
    (hOrtho : Q (tupleAverage v) ∈ (fixed U ⊤)ᗮ)
    (hm : 0 < (Fintype.card X : ℝ))
    (hColumns : ∀ b c : Fin 3, b ≠ c → ∀ g ∈ AbstractEJRootBlocks.block (A := A) color b c,
      ∃ (col : X → G) (hc : ((univ : Finset X) : Set X).Pairwise (fun i j => Commute (col i) (col j))),
        (∀ i, col i * col i = 1) ∧
        g = univ.noncommProd col hc ∧ ∀ i f, (∀ a, f a ≠ i) → U (col i) (v f) = v f) :
    ‖Q (tupleAverage v)‖ ≤ 16 * (Fintype.card K : ℝ) / Real.sqrt (Fintype.card X) := by
  classical
  let _ : Nonempty X := ⟨(hSurj 0).choose⟩
  let m : ℝ := Fintype.card X
  let k : ℝ := Fintype.card K
  let E := 2*k/m
  let w := Q (tupleAverage v)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hE : 0 ≤ E := by dsimp [E,k,m]; positivity
  have hRect (b c : Fin 3) (hbc : b ≠ c) (g : G)
      (hg : g ∈ AbstractEJRootBlocks.block (A := A) color b c) :
      ‖U g w - w‖ ≤ Real.sqrt m * E := by
    obtain ⟨col,hc,hh,rfl,hFix⟩ := hColumns b c hbc g hg
    have hCol (i : X) : ‖U (col i) w - w‖ ≤ E := by
      have hMv : ‖U (col i) (tupleAverage v) - tupleAverage v‖ ≤ 2*(k/m) :=
        (average_move (fun _ => weight K X) (fun _ => weight_nonneg K X) v hNorm
          (U (col i)).toLinearIsometry (fun f => ∃ a, f a = i)
          (fun f hf => hFix i f (fun a ha => hf ⟨a,ha⟩))).trans
          (mul_le_mul_of_nonneg_left (hit_column (K := K) i) (by norm_num))
      change ‖U (col i) (Q (tupleAverage v)) - Q (tupleAverage v)‖ ≤ E
      rw [hQComm, ← map_sub]
      have hr := (hQ _).trans hMv
      change _ ≤ 2*k/m
      exact hr.trans_eq (by ring)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.le hE)).1
    rw [mul_pow, Real.sq_sqrt hm.le]
    refine (commuting_finset_move_sq U univ col hc (fun i _ => hh i) w).trans ?_
    calc
      _ ≤ ∑ _ : X, E^2 := sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hE).2 (hCol i)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
  have hd := AbstractEJRectangleGap.distance_le_eight (A := A) color U hSurj w
    (Real.sqrt m * E) hRect
  rw [Submodule.starProjection_eq_self_iff.mpr hOrtho] at hd
  refine hd.trans_eq ?_
  change 8 * (Real.sqrt m * (2*k/m)) = 16*k/Real.sqrt m
  have hm' : 0 < m := hm
  calc
    _ = 16*k * (Real.sqrt m)^2 / (m*Real.sqrt m) := by
      field_simp [hs.ne', hm'.ne']
      ring
    _ = _ := by
      rw [Real.sq_sqrt hm'.le]
      field_simp [hs.ne', hm'.ne']

end HaltingLCS.SpectralRoots
