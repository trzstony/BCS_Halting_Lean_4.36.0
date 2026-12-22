module

public import Papers.LowTotalDegree.TupleFiberWeights
public import Papers.LowTotalDegree.TupleCodeSeparation
import Mathlib.Tactic

/-! The manuscript's pre-decoding cross-seed comparison applied to the original
state. The independent point is retained during the conditional variance
calculation, then removed by the polynomial separation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling
open scoped ComplexOrder

section Metric

variable {U X Z E : Type} [Fintype U] [Fintype Z] [NormedAddCommGroup E]

local notation "Samp" => (U × U × Z)

noncomputable def halfRMS (L : U → X) (p q : Samp → E) : ℝ :=
  weightedRMS univ (fun j => seededPointWeight L j / 2) p q

theorem halfRMS_sq (L : U → X) (p q : Samp → E) :
    halfRMS L p q ^ 2 = seedPointExpect L (fun u v z => ‖p (u,v,z) - q (u,v,z)‖ ^ 2 / 2) := by
  have hw (j : Samp) (_ : j ∈ (univ : Finset Samp)) :
      0 ≤ seededPointWeight L j / 2 := div_nonneg (seededPointWeight_nonneg L j) (by norm_num)
  unfold halfRMS
  rw [weightedRMS_sq _ _ hw, seedPointExpect_weight]
  exact sum_congr rfl fun _ _ => by ring

private theorem halfRMS_le_sqrt (L : U → X) (p q : Samp → E) {e : ℝ}
    (he : 0 ≤ e) (h : halfRMS L p q ^ 2 ≤ e) : halfRMS L p q ≤ Real.sqrt e := by
  have hn : 0 ≤ halfRMS L p q := weightedRMS_nonneg _ _ _ _
  exact (pow_le_pow_iff_left₀ hn (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp
    (by simpa only [Real.sq_sqrt he] using h)

theorem halfRMS_exchange_parties (L : U → X) (p q : Samp → E) :
    halfRMS L p q ^ 2 = halfRMS L q p ^ 2 := by
  simp only [halfRMS_sq, norm_sub_rev]

/-- The conditional seed variance at fixed point, followed by averaging over points. -/
theorem halfRMS_conditional_variance [Finite X] [InnerProductSpace ℝ E]
    (L : U → X) (p : U → Z → E) (r : X → Z → E) :
    halfRMS L (fun j => p j.1 j.2.2) (fun j => p j.2.1 j.2.2) ^ 2 ≤
      2 * halfRMS L (fun j => p j.1 j.2.2) (fun j => r (L j.1) j.2.2) ^ 2 := by
  simp only [halfRMS_sq, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), seedPointExpect_scale]
  rw [seedPointExpect_ignore_copy, seedPointExpect_point_first,
    avg_swap (univ : Finset U) (univ : Finset Z) (fun u z => ‖p u z - r (L u) z‖ ^ 2)]
  have hh := avg_mono (univ : Finset Z) (fun z _ =>
    seed_pair_variance_fixed L (fun u => p u z) (fun x => r x z))
  rw [avg_scale] at hh
  linarith only [hh]

end Metric

variable {F G A U X ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype G] [Fintype U] [Finite X]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Poly" => MvPolynomial (Fin m) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Samp" => (U × U × Pt)
local notation "VState" => PiLp 2 (fun _ : ι × κ =>
  PiLp 2 (fun _ : F => EuclideanSpace ℂ (ι × κ)))

/-- The checked point evaluation is a grouping of the complete polynomial outcome. -/
def evaluateOutcome (p : G → Poly) (z : Pt) : G → F := fun g => eval z (p g)

omit [Field F] [DecidableEq F] [Finite X] in
theorem halfRMS_probability {ρ : Density} (hρ : ρ.PosSemidef) (L : U → X)
    (P : Samp → POVM F ι) (Q : Samp → POVM F κ)
    (hP : ∀ j, IsProjPOVM (P j)) (hQ : ∀ j, IsProjPOVM (Q j)) :
    halfRMS L (fun j => densityLeftList hρ (P j)) (fun j => densityRightList hρ (Q j)) ^ 2 =
      seedPointExpect L (fun u v z => MixedBlock.prob ρ (P (u,v,z)) (Q (u,v,z)) (· ≠ ·)) := by
  rw [halfRMS_sq]
  refine congrArg (seedPointExpect L) (funext fun u => funext fun v => funext fun z => ?_)
  rw [density_vector_disagreement hρ _ _ (hP _) (hQ _)]
  ring

omit [DecidableEq F] [Fintype A] in
/-- Actual cross-seed disagreement bounded by (9(e+a)). Here `P,Q` return
polynomials and do not see the point, `B` is Bob's original point answer,
and `R` sees the seed only via the original question `L u`. -/
theorem predecode_cross_seed_nine {ρ : Density} (hρ : ρ.PosSemidef)
    (L : U → X) (p : G → Poly) (hp : ∀ g, (p g).totalDegree ≤ d)
    (read : Poly → A)
    (P : U → POVM G ι) (Q : U → POVM G κ) (B : U → Pt → POVM F κ)
    (R : X → Pt → POVM F ι) (hP : ∀ u, IsProjPOVM (P u)) (hQ : ∀ u, IsProjPOVM (Q u))
    (hB : ∀ u z, IsProjPOVM (B u z)) (hR : ∀ x z, IsProjPOVM (R x z))
    {e a : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a)
    (hgap : (9 : ℝ) / 10 ≤ 1 - (d : ℝ) / Fintype.card F)
    (hSame : (avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (P u) (Q u) (fun g h => eval z (p g) ≠ eval z (p h))))) ≤ e)
    (hPoint : (avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (P u) (B u z) (fun g b => eval z (p g) ≠ b)))) ≤ e)
    (hPrediction : (avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (R (L u) z) (B u z) (· ≠ ·)))) ≤ a) :
    avg univ (fun u => avg (seedFiber L (L u)) (fun v =>
      MixedBlock.prob ρ (P v) (Q u) (fun g h => read (p g) ≠ read (p h)))) ≤ 9 * (e + a) := by
  classical
  let pv : U → Pt → VState := fun u z =>
    densityLeftList hρ (mapOutcome (evaluateOutcome p z) (P u))
  let qv : U → Pt → VState := fun u z =>
    densityRightList hρ (mapOutcome (evaluateOutcome p z) (Q u))
  let rv : X → Pt → VState := fun x z => densityLeftList hρ (R x z)
  let pl : Samp → VState := fun j => pv j.1 j.2.2
  let copy : Samp → VState := fun j => pv j.2.1 j.2.2
  let qr : Samp → VState := fun j => qv j.1 j.2.2
  let br : Samp → VState := fun j => densityRightList hρ (B j.1 j.2.2)
  let rl : Samp → VState := fun j => rv (L j.1) j.2.2
  let H := avg univ (fun u => avg (seedFiber L (L u)) (fun v =>
    MixedBlock.prob ρ (P v) (Q u) (fun g h => read (p g) ≠ read (p h))))
  have hH : 0 ≤ H := avg_nonneg _ fun _ _ => avg_nonneg _ fun _ _ =>
    BCSHalting.RecoveryDistance.prob_nonneg hρ _ _ _
  have hSame' : halfRMS L qr pl ^ 2 ≤ e := by
    rw [halfRMS_exchange_parties]
    change halfRMS L (fun j : Samp => densityLeftList hρ (mapOutcome _ (P j.1)))
      (fun j : Samp => densityRightList hρ (mapOutcome _ (Q j.1))) ^ 2 ≤ e
    rw [halfRMS_probability hρ L _ _ (fun j => mapOutcome_isProj _ _ (hP j.1))
      (fun j => mapOutcome_isProj _ _ (hQ j.1))]
    simpa only [BCSHalting.RecoveryDistance.prob_map hρ, seedPointExpect_ignore_copy,
      evaluateOutcome] using hSame
  have hPoint' : halfRMS L pl br ^ 2 ≤ e := by
    change halfRMS L (fun j : Samp => densityLeftList hρ (mapOutcome _ (P j.1)))
      (fun j : Samp => densityRightList hρ (B j.1 j.2.2)) ^ 2 ≤ e
    rw [halfRMS_probability hρ L _ _ (fun j => mapOutcome_isProj _ _ (hP j.1))
      (fun j => hB j.1 j.2.2)]
    have hm (u : U) (z : Pt) : MixedBlock.prob ρ (mapOutcome (evaluateOutcome p z) (P u)) (B u z)
        (· ≠ ·) = MixedBlock.prob ρ (P u) (B u z) (fun g b => eval z (p g) ≠ b) := by
      have h := BCSHalting.RecoveryDistance.prob_map hρ (P u) (B u z)
        (evaluateOutcome p z) id (· ≠ ·)
      rwa [mapOutcome_id] at h
    simpa only [hm, seedPointExpect_ignore_copy] using hPoint
  have hPred' : halfRMS L br rl ^ 2 ≤ a := by
    rw [halfRMS_exchange_parties]
    change halfRMS L (fun j : Samp => densityLeftList hρ (R (L j.1) j.2.2))
      (fun j : Samp => densityRightList hρ (B j.1 j.2.2)) ^ 2 ≤ a
    rw [halfRMS_probability hρ L _ _ (fun j => hR (L j.1) j.2.2) (fun j => hB j.1 j.2.2)]
    change seedPointExpect L (fun u _ z => MixedBlock.prob ρ (R (L u) z) (B u z) (· ≠ ·)) ≤ a
    rwa [seedPointExpect_ignore_copy]
  have hSep : (1 - (d : ℝ) / Fintype.card F) * H ≤ halfRMS L qr copy ^ 2 := by
    rw [halfRMS_exchange_parties]
    change _ ≤ halfRMS L (fun j : Samp => densityLeftList hρ (mapOutcome _ (P j.2.1)))
      (fun j : Samp => densityRightList hρ (mapOutcome _ (Q j.1))) ^ 2
    rw [halfRMS_probability hρ L _ _ (fun j => mapOutcome_isProj _ _ (hP j.2.1))
      (fun j => mapOutcome_isProj _ _ (hQ j.1))]
    unfold H seedPointExpect
    rw [← avg_scale]
    refine avg_mono _ fun u _ => ?_
    rw [← avg_scale]
    refine avg_mono _ fun v _ => ?_
    simpa only [BCSHalting.RecoveryDistance.prob_map hρ, evaluateOutcome] using
      decoded_cross_seed_gap hρ (P v) (Q u) p hp read
  have hVar : halfRMS L pl copy ^ 2 ≤ 2 * halfRMS L pl rl ^ 2 := by
    let _ : InnerProductSpace ℝ VState := InnerProductSpace.complexToReal
    exact halfRMS_conditional_variance L pv rv
  exact reseed_metric_nine _ _ (fun j _ =>
    div_nonneg (seededPointWeight_nonneg L j) (by norm_num)) qr pl copy br rl hgap hH he ha
      (halfRMS_le_sqrt L _ _ he hSame') (halfRMS_le_sqrt L _ _ he hPoint')
      (halfRMS_le_sqrt L _ _ ha hPred') hVar hSep

end Papers.LowTotalDegree.Tuple
