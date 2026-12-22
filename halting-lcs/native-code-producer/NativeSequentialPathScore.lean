import NativeSequentialUnitaryDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 250000
namespace HaltingLCS.NativeSequentialUnitaryDensity

open Matrix MIPRE.ValueApprox
open scoped BigOperators Matrix.Norms.L2Operator

variable {I H n m : Type*} [Fintype I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]

/-- A finite accepted transcript contains chronological local operations,
each linear in the appropriate history-indexed unitary. The linear lift
is where the selected output projection and tensor-factor action reside. -/
noncomputable def pathOp (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (U : I → Matrix n n ℂ) : List H → Matrix m m ℂ
  | [] => 1
  | h::l => lift h (U (history h)) * pathOp history lift U l

noncomputable def pathPhase (history : H → I) (z : I → ℂ) (l : List H) : ℂ :=
  (l.map fun h => z (history h)).prod

theorem phase_pathOp (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (U : I → Matrix n n ℂ) (z : I → ℂ) (l : List H) :
    pathOp history lift (fun i => z i • U i) l =
      pathPhase history z l • pathOp history lift U l := by
  induction l with
  | nil => simp [pathOp,pathPhase]
  | cons h l ih =>
    simp only [pathOp, pathPhase, List.map_cons, List.prod_cons, LinearMap.map_smul]
    rw [ih, smul_mul_smul_comm]
    rfl

theorem pathPhase_norm (history : H → I) (z : I → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (l : List H) : ‖pathPhase history z l‖ = 1 := by
  induction l with
  | nil => simp [pathPhase]
  | cons h l ih => simp [pathPhase, hz] at ih ⊢

noncomputable def energy (v : m → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem energy_smul (v : m → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    energy (z • v) = energy v := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq, norm_mul, hz]

theorem energy_pos {v : m → ℂ} (hv : v ≠ 0) : 0 < energy v := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hne
  have hi' : 0 < Complex.normSq (v i) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hi) _
  exact hi'.trans_le (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

/-- Finite sum of accepted branches. We store path order in the list,
allow repeated histories, and keep the input state unnormalized. -/
noncomputable def pathScore (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (branches : List (ℚ × List H))
    (p : (I → Matrix n n ℂ) × (m → ℂ)) : ℝ :=
  (branches.map fun b => (b.1 : ℝ) *
      energy (pathOp history lift p.1 b.2 *ᵥ p.2)).sum / energy p.2

theorem pathScore_phase (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (branches : List (ℚ × List H))
    (U : I → Matrix n n ℂ) (ψ : m → ℂ) (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    pathScore history lift branches ((fun i => z i • U i),ψ) =
      pathScore history lift branches (U,ψ) := by
  unfold pathScore
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  dsimp only
  rw [phase_pathOp, Matrix.smul_mulVec, energy_smul _ _ (pathPhase_norm history z hz b.2)]

theorem pathOp_continuous (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (l : List H) :
    Continuous (fun U : I → Matrix n n ℂ => pathOp history lift U l) := by
  induction l with
  | nil => exact continuous_const
  | cons h l ih =>
    exact (((lift h).continuous_of_finiteDimensional.comp (continuous_apply (history h)))).mul ih

theorem energy_continuous : Continuous (energy (m := m)) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem pathScore_continuousAt (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (branches : List (ℚ × List H))
    (U : I → Matrix n n ℂ) (ψ : m → ℂ) (hψ : ψ ≠ 0) :
    ContinuousAt (pathScore history lift branches) (U,ψ) := by
  have hbranch (b : ℚ × List H) : Continuous (fun p :
      (I → Matrix n n ℂ) × (m → ℂ) =>
      (b.1 : ℝ) * energy (pathOp history lift p.1 b.2 *ᵥ p.2)) := by
    apply continuous_const.mul
    apply energy_continuous.comp
    apply continuous_pi
    intro i
    unfold Matrix.mulVec dotProduct
    apply continuous_finsetSum
    intro j _
    exact (((pathOp_continuous history lift b.2).comp continuous_fst).matrix_elem i j).mul
      ((continuous_apply j).comp continuous_snd)
  have hsum : Continuous (fun p : (I → Matrix n n ℂ) × (m → ℂ) =>
      (branches.map fun b => (b.1 : ℝ) * energy (pathOp history lift p.1 b.2 *ᵥ p.2)).sum) := by
    induction branches with
    | nil => exact continuous_const
    | cons b bs ih => exact (hbranch b).add ih
  exact hsum.continuousAt.div (energy_continuous.comp continuous_snd).continuousAt
    (energy_pos hψ).ne'

theorem pathScore_rational_witness (history : H → I)
    (lift : H → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (branches : List (ℚ × List H)) (U : I → Matrix n n ℂ) (ψ : m → ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup n ℂ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : t < pathScore history lift branches (U,ψ)) :
    ∃ (V : I → Matrix n n ℂ) (u : m → ℂ), u ≠ 0 ∧
      (∀ i, V i ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ i, EntriesIn GaussianRat (V i)) ∧ (∀ j, u j ∈ GaussianRat) ∧
      t < pathScore history lift branches (V,u) :=
  strict_payoff_witness _ U ψ hψ hU t ht
     (fun z hz => pathScore_phase history lift branches U ψ z hz)
     (fun _z _ => pathScore_continuousAt history lift branches _ ψ hψ)

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.pathScore_rational_witness
