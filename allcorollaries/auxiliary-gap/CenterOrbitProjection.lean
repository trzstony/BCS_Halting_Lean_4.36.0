import AuxiliaryExactH
import Papers.LowTotalDegree.BCSHalting.TracialBoundedExpectation
import Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer

/-! On bounded coordinates the ambient P expectation is central as
soon as the actual P orbit is central. This uses the closedness of
commutation in the normalized tracial Hilbert metric, not an assumption
that a selected coordinate model is invariant at each index. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.AuxiliaryGap.CenterOrbitProjection

open Filter UniformSpace
open Papers.LowTotalDegree.BCSHalting
open TracialMatrixQuotient (BSeq RingQuotient q norm₂ norm₂_mul_bounds)
open TracialHilbertAction TracialDenseBounds TracialBoundedClosure
open TracialBoundedAlgebra TracialBoundedExpectation
open TracialQuotientAction (exactAction)
open LocalCenterNormalizer (centerIn)
open HilbertFixedProjection
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
local notation "Q" => RingQuotient dim (↑Ω : Filter ℕ)
local notation "qM" => q dim (↑Ω : Filter ℕ)
local notation "L" => L2 dim Ω
local notation "bs" => BSeq dim

theorem dense_mul_left_le (F X Y : bs) (K : ℝ) (hF : BoundBy dim K F) :
    ‖dense dim Ω (F * X) - dense dim Ω (F * Y)‖ ≤ K * ‖dense dim Ω X - dense dim Ω Y‖ := by
  apply le_of_tendsto_of_tendsto (dense_dist_limit dim Ω _ _)
    (tendsto_const_nhds.mul (dense_dist_limit dim Ω _ _))
  apply Eventually.of_forall
  intro i
  change norm₂ dim i (F.val i * X.val i - F.val i * Y.val i) ≤ K * norm₂ dim i (X.val i - Y.val i)
  rw [← mul_sub]
  exact (norm₂_mul_bounds dim i _ _ (hF i _)).1

theorem dense_mul_right_le (F X Y : bs) (K : ℝ) (hF : BoundBy dim K F) :
    ‖dense dim Ω (X * F) - dense dim Ω (Y * F)‖ ≤ K * ‖dense dim Ω X - dense dim Ω Y‖ := by
  apply le_of_tendsto_of_tendsto (dense_dist_limit dim Ω _ _)
    (tendsto_const_nhds.mul (dense_dist_limit dim Ω _ _))
  apply Eventually.of_forall
  intro i
  change norm₂ dim i (X.val i * F.val i - Y.val i * F.val i) ≤ K * norm₂ dim i (X.val i - Y.val i)
  rw [← sub_mul]
  exact (norm₂_mul_bounds dim i _ _ (hF i _)).2

def denseCommutant (S : Set Q) : Set L :=
  {v | ∃ X : bs, dense dim Ω X = v ∧ ∀ u ∈ S, Commute u (qM X)}

theorem denseCommutant_convex (S : Set Q) : Convex ℝ (denseCommutant dim Ω S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨X,rfl,hX⟩ := hx
  obtain ⟨Y,rfl,hY⟩ := hy
  refine ⟨(a : ℂ) • X + (b : ℂ) • Y, ?_, fun u hu => ?_⟩
  · change denseLinear dim Ω ((a : ℂ) • X + (b : ℂ) • Y) = _
    rw [map_add, map_smul, map_smul]
    rfl
  · rw [(qM).map_add]
    apply Commute.add_right
    · change Commute u ((a : ℂ) • qM X)
      change u * ((a : ℂ) • qM X) = ((a : ℂ) • qM X) * u
      rw [mul_smul_comm, smul_mul_assoc, (hX u hu).eq]
    · change Commute u ((b : ℂ) • qM Y)
      change u * ((b : ℂ) • qM Y) = ((b : ℂ) • qM Y) * u
      rw [mul_smul_comm, smul_mul_assoc, (hY u hu).eq]

theorem denseCommutant_closure (S : Set Q) (Y : bs)
    (hY : dense dim Ω Y ∈ closure (denseCommutant dim Ω S)) :
    ∀ u ∈ S, Commute u (qM Y) := by
  intro u hu
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨K,hK,hF⟩ := F.property
  have hInj : Function.Injective (coeL2 dim Ω) := UniformSpace.Completion.coe_injective _
  change qM F * qM Y = qM Y * qM F
  rw [← (qM).map_mul, ← (qM).map_mul]
  apply hInj
  change dense dim Ω (F * Y) = dense dim Ω (Y * F)
  have hc : ‖dense dim Ω (F * Y) - dense dim Ω (Y * F)‖ ≤ 0 := by
    by_contra! hp
    let d := ‖dense dim Ω (F * Y) - dense dim Ω (Y * F)‖
    obtain ⟨v,⟨Z,rfl,hZ⟩,hδ⟩ := Metric.mem_closure_iff.mp hY (d / (2*K+1))
      (div_pos hp (by positivity))
    have hs' : qM F * qM Z = qM Z * qM F := (hZ (qM F) hu).eq
    rw [← (qM).map_mul, ← (qM).map_mul] at hs'
    have hs : dense dim Ω (F * Z) = dense dim Ω (Z * F) :=
      congrArg (coeL2 dim Ω) hs'
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (dense dim Ω (F * Y)) (dense dim Ω (F * Z)) (dense dim Ω (Y * F))
    rw [hs] at ht
    have hL := dense_mul_left_le dim Ω F Y Z K hF
    rw [hs] at hL
    have hR := dense_mul_right_le dim Ω F Z Y K hF
    rw [norm_sub_rev (dense dim Ω Z) (dense dim Ω Y)] at hR
    have hNear : ‖dense dim Ω Y - dense dim Ω Z‖ < d / (2*K+1) := by
      simpa only [dist_eq_norm] using hδ
    have hh := (lt_div_iff₀ (show 0 < 2*K+1 by positivity)).mp hNear
    change d ≤ _ at ht
    nlinarith only [ht,hL,hR,hh,norm_nonneg (dense dim Ω Y - dense dim Ω Z)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)

variable {G : Type} [Group G]

/-- A bounded representative of a P projection remains in the exact
commutant shared by its P orbit. -/
theorem expectation_preserves_commutant (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : G →* ALTTracialTransition.QuotUnits dim Ω) (S : Set Q) (X : bs)
    (hOrbit : ∀ g u, u ∈ S → Commute u (exactAction dim Ω φ g (qM X))) :
    ∃ Y : bs, dense dim Ω Y = expectation (action dim Ω φ) (dense dim Ω X) ∧
      ∀ u ∈ S, Commute u (qM Y) := by
  obtain ⟨K,hK,hX⟩ := X.property
  obtain ⟨Y,_,hY⟩ := expectation_preserves_bound dim Ω hΩ φ K hK X hX
  have he : dense dim Ω Y = expectation (action dim Ω φ) (dense dim Ω X) := hY
  refine ⟨Y,he,denseCommutant_closure dim Ω S Y ?_⟩
  rw [he]
  let π := action dim Ω φ
  let x := dense dim Ω X
  have ho : HilbertOrbitExpectation.orbit π x ⊆ denseCommutant dim Ω S := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨U,hU⟩ := QuotientGroup.mk_surjective (φ g)
    let Z := conjugated dim U X
    have hZ : dense dim Ω Z = π g x := dense_conjugated dim Ω φ g U X hU
    refine ⟨Z,hZ,?_⟩
    have hact : π g x = coeL2 dim Ω (exactAction dim Ω φ g (qM X)) := action_coe dim Ω φ g (qM X)
    have hInj : Function.Injective (coeL2 dim Ω) := UniformSpace.Completion.coe_injective _
    have hz' : qM Z = exactAction dim Ω φ g (qM X) := hInj (hZ.trans hact)
    rw [hz']
    exact hOrbit g
  exact closure_mono (convexHull_min ho (denseCommutant_convex dim Ω S))
    (HilbertOrbitExpectation.expectation_mem_orbitHull π x)

/-- Specialization to the center of a literal unitary tuple commutant. -/
theorem expectation_center (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : G →* ALTTracialTransition.QuotUnits dim Ω) (S : Set Q) (X : bs)
    (hOrbit : ∀ g, exactAction dim Ω φ g (qM X) ∈ centerIn (Subring.centralizer S)) :
    ∃ Y : bs, dense dim Ω Y = expectation (action dim Ω φ) (dense dim Ω X) ∧
      qM Y ∈ centerIn (Subring.centralizer S) := by
  let W : Set Q := S ∪ Subring.centralizer S
  have hw (g : G) (u : Q) (hu : u ∈ W) : Commute u (exactAction dim Ω φ g (qM X)) := by
    rcases hu with hu | hu
    · exact (Subring.mem_centralizer_iff.mp (hOrbit g).1) _ hu
    · exact ((hOrbit g).2 u hu).symm
  obtain ⟨Y, hY, hC⟩ := expectation_preserves_commutant dim Ω hΩ φ W X hw
  exact ⟨Y,hY,⟨Subring.mem_centralizer_iff.mpr (fun u hu => hC u (Or.inl hu)),
    fun u hu => (hC u (Or.inr hu)).symm⟩⟩

end

end HaltingLCS.AuxiliaryGap.CenterOrbitProjection
