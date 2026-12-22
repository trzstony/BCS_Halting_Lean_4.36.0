import GermCenterStability
import CenterPartition
import RootWalkLimit

/-! The manuscript's actual lazy weighted walk on the finite centers
provided by ALT, with the inherited P gap and the κ/64 expanding
partition. The only model input is the precise ALT result. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace HaltingLCS.AuxiliaryGap.GermActualCenterPartition

open Filter Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendTraceGerm.ApproxRoots (coeff)
open HaltingLCS.SpectralRoots.SteinbergPresentation (gen Steinberg)
open HaltingLCS.CenterWalk
open CenterMarkovNormalized CenterRankClassCoordinateAlgebra
open TracialMatrixQuotient (BSeq norm₂)
open TracialHilbertAction TracialDenseBounds
open ALTModelCenterAtoms
open scoped BigOperators Matrix.Norms.Frobenius Topology

noncomputable section

variable {r : ℕ} {hr : 4 < r} [Fact (4 < r)]
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ} {S : Type}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (↑Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (↑Ω : Filter ℕ) D A.unit)

local instance : Nonempty (GermFirstBlock.FirstPairs r) := GermFirstBlock.firstPairs_nonempty (Fact.out : 4 < r)
local notation "need" => GermFirstBlock.need (D := D)
local notation "adim" => dimensions dim need
local notation "U" => reconstructionTuple dim need (GermRootCoordinates.family A)

variable [hDim : ∀ i : ℕ, Nonempty (Fin (GermFirstBlock.amplifiedDim (dim := dim) (D := D) i))]
variable (M : ∀ i : ℕ, ALTRankAlgebraData.Data
  (d := Fin (GermFirstBlock.amplifiedDim (dim := dim) (D := D) i)))
local instance (i : ℕ) : Fintype (M i).J := (M i).fintype
local instance (i : ℕ) : DecidableEq (M i).J := (M i).decEq

local notation "Z" => rankAtoms adim M
local notation "W" => (fun i => w (Z i) (rootsSample (GermFirstBlock.firstRoots A) i))
local notation "hW" => walkReversible Z (rootsSample (GermFirstBlock.firstRoots A))
local notation "μZ" => (fun i => μ (Z i))
local notation "hSum" => (fun i => μ_sum (Z i))
local notation "hn" => atom_ne_zero adim M
local notation "hPos" => (fun i => mass_positive (Z i) (hn i))
local notation "cclass" => WeightedInvariant.completeClass μZ (hW).mass_nonneg hSum Ω

theorem normalized_form_difference {f g : WeightedInvariant.BoundedSeq (fun i => (M i).J)}
    (X Y : BSeq adim) (hX : ∀ i, X.val i = formAlg (Z i) (f.val i))
    (hY : ∀ i, Y.val i = formAlg (Z i) (g.val i)) :
    ‖cclass f - cclass g‖ = ‖dense adim Ω X - dense adim Ω Y‖ := by
  have hf := WeightedInvariant.norm_completeClass_limit μZ (hW).mass_nonneg hSum Ω (f - g)
  rw [WeightedInvariant.completeClass_sub] at hf
  have hg := dense_dist_limit adim Ω X Y
  have he (i : ℕ) : norm₂ adim i (X.val i - Y.val i) =
      Real.sqrt (WeightedInvariant.massSq (μ (Z i)) (f.val i - g.val i)) := by
    apply (sq_eq_sq₀ (TracialMatrixQuotient.norm₂_nonneg _ _ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (WeightedInvariant.massSq_nonneg _ _ ((hW).mass_nonneg i)),
      hX, hY, ← map_sub]
    exact formAlg_normalized_norm_sq adim M i (f.val i - g.val i)
  exact tendsto_nhds_unique hf (hg.congr' (Eventually.of_forall he))

include hunit in
theorem actual_center_bounded_gap (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hM : Model adim Ω U M) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ f : WeightedInvariant.BoundedSeq (fun i => (M i).J),
        let x := cclass f
        κ * ‖x - WeightedInvariant.invariantProjection μZ W hW hSum Ω x‖ ^ 2 ≤
          (1 - WeightedInvariant.completedWalk μZ W hW hPos hSum Ω).reApplyInnerSelf x := by
  let c : ℝ := 144 * r
  let b : ℝ := 8 * Fintype.card (GermFirstBlock.FirstPairs r)
  have hb : 0 < b := by dsimp [b]; positivity
  let κ := (1 + c ^ 2 * b)⁻¹
  have hκ : 0 < 1 + c ^ 2 * b := by positivity
  refine ⟨κ,inv_pos.mpr hκ, (inv_lt_one₀ hκ).mpr (lt_add_of_pos_right _ (by positivity)), ?_⟩
  intro f
  obtain ⟨K,hK⟩ := f.property
  let X := ofComplexCoefficients adim M f.val K hK
  have hXf : ∀ i, X.val i = formAlg (Z i) (f.val i) := fun _ => rfl
  have hX : ∀ i, X.val i = formComplex (Z i) (f.val i) := fun i =>
    (hXf i).trans (formAlg_eq_formComplex adim M i _)
  have hC := ofComplexCoefficients_mem_center adim Ω U M hM f.val K hK
  obtain ⟨Y,hY,hYC⟩ := GermCenterStability.firstProjection_in_center A coords hunit hΩ X hC
  obtain ⟨Y',g,K',_,hq,hform,hg⟩ :=
    bounded_center_coefficients adim Ω U M hM (TracialMatrixQuotient.q adim Ω Y) hYC
  let g' : WeightedInvariant.BoundedSeq (fun i => (M i).J) := ⟨g,⟨K',hg⟩⟩
  have hY' : dense adim Ω Y' = GermFirstCenterGap.firstProjection A coords hunit (dense adim Ω X) :=
    (congrArg (coeL2 adim Ω) hq).trans hY
  have hY'f : ∀ i, Y'.val i = formComplex (Z i) (g'.val i) := fun i =>
    (hform i).trans (formAlg_eq_formComplex adim M i _)
  have hComm (p : GermFirstBlock.FirstPairs r) (a : ∀ i, D i) :
      Commute (TracialMatrixQuotient.q adim Ω
        (TracialMatrixQuotient.unitaryMatrix adim (fun i => (GermFirstBlock.firstRoots A i p (a i)).toMul)))
        (TracialMatrixQuotient.q adim Ω Y') := by
    let u := TracialUnitaryQuotient.q (↑Ω : Filter ℕ) adim
      (fun i => (GermFirstBlock.firstRoots A i p (a i)).toMul)
    apply (completed_fixed_iff_commute Ω adim u (TracialMatrixQuotient.q adim Ω Y')).mp
    let g₀ := gen p.val.1 p.val.2 p.property (coeff coords (cls (↑Ω : Filter ℕ) D a))
    change completedRep Ω adim u (dense adim Ω Y') = dense adim Ω Y'
    rw [show u = GermFirstCenterGap.firstQuotientRep A coords hunit g₀ from
      (GermFirstBlock.firstRoot_coordinate A coords hunit p.val.1 p.val.2 p.property a).symm, hY']
    exact HilbertFixedProjection.expectation_fixed
      (action adim Ω (GermFirstCenterGap.firstQuotientRep A coords hunit)) (dense adim Ω X) g₀
  let _ (i : ℕ) : FiniteDimensional (ZMod 2) (D i) :=
    Module.Finite.of_fg_top ⟨Finset.univ, by simp⟩
  have hInv := (invariant_iff_root_commutators Z (GermFirstBlock.firstRoots A)
    (fun i => Module.finBasis (ZMod 2) (D i)) (↑Ω : Filter ℕ) g' Y' hY'f).mpr hComm
  have hNull : WeightedInvariant.EnergyNull W Ω g' :=
    (WeightedInvariant.mem_invariantAlgebra_iff μZ W hW (↑Ω : Filter ℕ) g').mp hInv
  have hFix : cclass g' ∈ WeightedInvariant.invariantHilbertSubspace μZ W hW hSum Ω :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g',hNull,rfl⟩)
  have hNorm : ‖cclass f - cclass g'‖ = ‖dense adim Ω X - dense adim Ω Y'‖ :=
    normalized_form_difference A M X Y' hXf hform
  rw [hY'] at hNorm
  have hAmbient := GermFirstCenterGap.first_projection_from_walk A coords hunit Z hn f X hX
  let P := WeightedInvariant.invariantProjection μZ W hW hSum Ω
  let E := GermFirstCenterGap.energy A Z hn f
  have hE : 0 ≤ E := GermFirstCenterGap.energy_nonneg A Z hn f
  have hDist : ‖cclass f - P (cclass f)‖ ≤ ‖cclass f - cclass g'‖ := by
    change ‖cclass f - (WeightedInvariant.invariantHilbertSubspace μZ W hW hSum Ω).starProjection (cclass f)‖ ≤ _
    rw [Submodule.starProjection_minimal]
    exact ciInf_le
      (show BddBelow (Set.range (fun v : WeightedInvariant.invariantHilbertSubspace μZ W hW hSum Ω =>
        ‖cclass f - (v : _)‖)) from
          ⟨0,fun _ h => by obtain ⟨v,rfl⟩ := h; exact norm_nonneg _⟩) ⟨_,hFix⟩
  have hBound : ‖cclass f - P (cclass f)‖ ≤ c * Real.sqrt (b*E) :=
    hDist.trans (hNorm.trans_le hAmbient)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hb.le hE)] at hSq
  change (1 + c ^ 2 * b)⁻¹ * ‖cclass f - P (cclass f)‖ ^ 2 ≤ E
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hκ).mpr
  nlinarith only [hSq,hE]

include hunit in
theorem actual_center_partition (hΩ : (Ω : Filter ℕ) ≤ atTop) (hM : Model adim Ω U M) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
     Nonempty (WeightedInvariant.ExpandingPartitionConclusion μZ W hW hPos Ω κ) := by
  obtain ⟨κ,hκ,hκ₁,hGap⟩ := actual_center_bounded_gap A coords hunit M hΩ hM
  refine ⟨κ,hκ,hκ₁,?_⟩
  exact actual_expanding_partition Z (rootsSample (GermFirstBlock.firstRoots A)) hn Ω
    (by simpa only [Filter.Tendsto, Filter.map_id] using hΩ) κ hκ hκ₁ hGap

end

end HaltingLCS.AuxiliaryGap.GermActualCenterPartition
