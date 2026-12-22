import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic

/-! A finite product of commuting involutions moves a vector by at
most the square root of the sum of squared individual displacements. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open Finset
open scoped BigOperators InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

theorem commuting_mul_move_sq (a b : G) (hab : Commute a b) (hb : b*b=1) (v : H) :
    ‖U (a*b) v - v‖ ^ 2 ≤ ‖U a v - v‖ ^ 2 + ‖U b v - v‖ ^ 2 := by
  have hb2 (x : H) : U b (U b x) = x := by rw [← act_mul, hb, map_one]; rfl
  have hc (x : H) : U b (U a x) = U a (U b x) := by
    rw [← act_mul, ← act_mul, hab.eq]
  let p := (1/2 : ℝ) • (v + U b v)
  let n := (1/2 : ℝ) • (v - U b v)
  have hp : U b p = p := by
    dsimp only [p]
    rw [map_smul, map_add, hb2, add_comm]
  have hn : U b n = -n := by
    dsimp only [n]
    rw [map_smul, map_sub, hb2, ← smul_neg, neg_sub]
  have hv : v = p + n := by
    dsimp only [p,n]
    rw [← smul_add]
    have he : (v + U b v) + (v - U b v) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    rw [he, smul_smul]
    norm_num
  have ortho (x y : H) (hx : U b x = x) (hy : U b y = -y) : ⟪x,y⟫_ℝ = 0 := by
    have h := (U b).toLinearIsometry.inner_map_map x y
    change ⟪U b x, U b y⟫_ℝ = ⟪x, y⟫_ℝ at h
    rw [hx,hy,inner_neg_right] at h
    linarith
  let x := U a p - p
  let y := U a n - n
  let z := -U a n - n
  have hx : U b x = x := by dsimp only [x]; rw [map_sub, hc, hp]
  have hy : U b y = -y := by dsimp only [y]; rw [map_sub, hc, hn, map_neg, neg_sub_neg, neg_sub]
  have hz : U b z = -z := by
    dsimp only [z]
    rw [map_sub, map_neg, hc, hn, map_neg, neg_neg, neg_sub]
    abel
  have ha : U a v - v = x + y := by
    rw [hv, map_add]
    dsimp only [x,y]
    abel
  have hba : U (a*b) v - v = x + z := by
    rw [act_mul, hv, map_add, hp, hn, map_add, map_neg]
    dsimp only [x,z]
    abel
  have hbb : U b v - v = (-2 : ℝ) • n := by
    rw [hv, map_add, hp, hn, neg_smul, two_smul]
    abel
  have hbNorm : ‖U b v - v‖ ^ 2 = (2 * ‖n‖) ^ 2 := by
    rw [hbb, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg]
  have hzNorm : ‖z‖ ≤ 2 * ‖n‖ := by
    dsimp only [z]
    calc
      _ ≤ ‖-U a n‖ + ‖n‖ := norm_sub_le _ _
      _ = 2 * ‖n‖ := by rw [norm_neg, (U a).norm_map, two_mul]
  have hzSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hzNorm
  rw [ha, hba, hbNorm, norm_add_sq_real, norm_add_sq_real, ortho x z hx hz, ortho x y hx hy]
  linarith only [hzSq, sq_nonneg ‖y‖]

theorem commuting_finset_move_sq {I : Type*} [DecidableEq I]
    (s : Finset I) (g : I → G) (hc : (s : Set I).Pairwise (fun i j => Commute (g i) (g j)))
    (hi : ∀ i ∈ s, g i * g i = 1) (v : H) :
    ‖U (s.noncommProd g hc) v - v‖ ^ 2 ≤ ∑ i ∈ s, ‖U (g i) v - v‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let hcs := hc.mono (show (↑s : Set I) ⊆ ↑(insert a s) from by
      intro j hj
      exact Finset.mem_insert_of_mem hj)
    have hcomm : Commute (s.noncommProd g hcs) (g a) := by
      exact (noncommProd_commute s g hcs (g a) fun j hj =>
        (hc (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self a s)
          (fun h => ha (h ▸ hj))).symm).symm
    have he : (insert a s).noncommProd g hc = s.noncommProd g hcs * g a := by
      rw [noncommProd_insert_of_notMem _ _ _ _ ha, hcomm.eq]
    rw [he, sum_insert ha]
    have hbound := commuting_mul_move_sq U _ _ hcomm (hi a (mem_insert_self a s)) v
    have hrest := ih hcs (fun i hi' => hi i (mem_insert_of_mem hi'))
    linarith only [hbound, hrest]

end HaltingLCS.SpectralRoots
