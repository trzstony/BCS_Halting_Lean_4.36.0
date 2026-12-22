module

public import Papers.LowTotalDegree.CutCheck
public import Papers.LowTotalDegree.JointClosing
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-!
# Instantiate the closing comparison on the spectral cut

All witnesses for the square-case marginal bound and the overlap contradiction are the
actual compressed projections. The remaining premise is restoration of enough mass with
the target energy bound for the concrete set of maps.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (S : Setup d ι)

variable {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)

local notation "N" => Below hH t
local notation "ZCut" => S.cutProjection (Vb hH t)
local notation "wCut" => (fun j : ι × Bool ↦ S.ν (Prod.fst j))
local notation "D" => averageCheckMap wCut ZCut
local notation "CM" => Matrix (N × N) (N × N) ℂ

set_option maxHeartbeats 400000 in
-- Instantiating the comparison elaborates matrix scalars over a dependent subtype.
/-- With the paper's range uncertainty, the actual spectral-cut maps meet the comparison
conditions other than the restoration estimate. -/
theorem cut_comparison [Nonempty N] {c : ℝ} (hc : c ≤ 4)
    (hBias : ∀ u : N → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u)
    (k : ℕ) (hr : 8 ≤ ((k + k : ℕ) : ℝ) * c / 4)
    {K : Set CM} (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : KHyp K)
    (hRestore : ∀ Φ ∈ K,
      let T := compPow D (k + k)
      let Y := ((1 - 1 / 128 : ℝ) • iteratedCheck wCut ZCut (k + k)) (comp (comp Φ T) Φ)
      11 / 12 ≤ mass Y ∧ ∃ V ∈ closure K, (V - Y).PosSemidef) :
    False := by
  have hV := Vb_isom hH t
  have hZ (i : ι × Bool) : (ZCut i).IsHermitian := (S.cutProjection_psd _ i).isHermitian
  have hAdm : ChoiMap.Adm D := by
    unfold ChoiMap.Adm
    rw [ofChoi_averageCheckMap wCut hZ]
    simpa only [Matrix.mul_one] using S.sum_cutProjection_sq_le _ hV
  have hb (u : N → ℂ) (hu : nsq u = 1) :
      ∑ i, S.ν i * |S.rangeBias (Vb hH t) i u| ≤ 1 - c / 2 := by
    have hb' := hBias u
    change ∑ i, S.ν i * |S.rangeBias (Vb hH t) i u| ≤ (1 - c / 2) * nsq u at hb'
    simpa only [hu, mul_one] using hb'
  refine check_comparison (w := wCut) (Z := ZCut) (K := K) (fun i => S.ν_nonneg i.1) hZ
    (S.cutProjection_isContractive _ hV) hAdm hc k hr (S.cutCheck_survival _ hV hb)
    hne hconv hK ?_
  exact hRestore

end Papers.LowTotalDegree.Joint.Setup
