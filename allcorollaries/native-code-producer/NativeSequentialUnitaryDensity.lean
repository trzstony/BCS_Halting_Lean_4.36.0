import MIPRE.Foundations.ValueApprox.Dense
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! For a finite collection of local history-indexed unitaries, approximate
the entire collection at once. The phases can be selected independently of
the tolerance. Branch probabilities of interactive protocols are invariant
under those phases. The state is an unnormalized nonzero Gaussian-rational
vector; normalization can be done in the score by division by its norm
squared. This avoids deciding real closed fields. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeSequentialUnitaryDensity

open Matrix MIPRE.ValueApprox
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Choose the unit phase once, then approximate at every precision. -/
theorem fixed_phase_dense {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ η : ℝ, 0 < η →
      ∃ V : Matrix n n ℂ, V ∈ Matrix.unitaryGroup n ℂ ∧
        EntriesIn GaussianRat V ∧ ‖z • U - V‖ ≤ η := by
  obtain ⟨z, hz, hz1⟩ := exists_norm_eq_one_isUnit_one_add_smul U
  obtain ⟨S, hS, hSU⟩ := exists_isSkewHermitian_cayley_eq
    (smul_mem_unitaryGroup hU hz) hz1
  refine ⟨z,hz,?_⟩
  intro η hη
  have hδ : 0 < η / (2 * (Fintype.card n + 1)) := by positivity
  obtain ⟨T, hT, hTK, hTη⟩ := hS.exists_entriesIn_norm_sub_le hδ
  refine ⟨cayley T, cayley_mem_unitaryGroup hT, hTK.cayley, ?_⟩
  have hST : ‖S - T‖ ≤ η / 2 := by
    have hc : (0 : ℝ) ≤ Fintype.card n := by positivity
    calc ‖S - T‖ ≤ Fintype.card n * (η / (2 * (Fintype.card n + 1))) :=
          l2_opNorm_le_card_mul_of_entry_le hδ.le fun i j => by
            rw [Matrix.sub_apply]
            exact hTη i j
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ‖z • U - cayley T‖ = ‖cayley S - cayley T‖ := by rw [hSU]
    _ ≤ 2 * ‖S - T‖ := norm_cayley_sub_cayley_le hS hT
    _ ≤ 2 * (η / 2) := by gcongr
    _ = η := by ring

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Any strict inequality for a phase-invariant continuous finite
experiment is witnessed by exact rational unitaries and rational state
data. This is independent of the particular transcript polynomial. -/
theorem strict_payoff_witness
    (F : ((I → Matrix n n ℂ) × (J → ℂ)) → ℝ)
    (U : I → Matrix n n ℂ) (ψ : J → ℂ) (hψ : ψ ≠ 0)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup n ℂ) (t : ℝ) (ht : t < F (U,ψ))
    (hphase : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      F ((fun i => z i • U i),ψ) = F (U,ψ))
    (hcont : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      ContinuousAt F ((fun i => z i • U i),ψ)) :
    ∃ (V : I → Matrix n n ℂ) (u : J → ℂ), u ≠ 0 ∧
      (∀ i, V i ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ i, EntriesIn GaussianRat (V i)) ∧
      (∀ j, u j ∈ GaussianRat) ∧ t < F (V,u) := by
  classical
  choose z hz happrox using fun i => fixed_phase_dense (hU i)
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp (hcont z hz)
    (F (U,ψ)-t) (sub_pos.mpr ht)
  let η := min (δ / 2) (‖ψ‖ / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (norm_pos_iff.mpr hψ))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηψ : η < ‖ψ‖ := (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hψ))
  choose V hV hVK hVη using fun i => happrox i η hη
  obtain ⟨u,huK,huη⟩ := exists_forall_mem_norm_sub_le ψ hη
  have hVd : dist V (fun i => z i • U i) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact (hVη i).trans_lt hηδ
  have hud : dist u ψ ≤ η := by
    rw [dist_pi_le_iff hη.le]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact huη i
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, dist_zero_left] at hud
    exact (not_le_of_gt hηψ) hud
  have h := hbound (show dist (V,u) ((fun i => z i • U i),ψ) < δ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hVd,hud.trans_lt hηδ⟩)
  rw [hphase z hz, Real.dist_eq] at h
  refine ⟨V,u,hu0,hV,hVK,huK,?_⟩
  linarith [(abs_lt.mp h).1]

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.fixed_phase_dense
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.strict_payoff_witness
