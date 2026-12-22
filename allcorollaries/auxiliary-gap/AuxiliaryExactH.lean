import AuxiliaryOriginalAmplification
import CompletedTupleGlue
import ParabolicBoundFromMiddle
import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing

/-! The exact H action and the literal 24-plus-pairs tuple. The input assumptions identify the original
root coordinates of the given group representation; they do not
assume spectral gap, internality, or an approximate rank model. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.AuxiliaryGap

open Filter UniformSpace
open Papers.LowTotalDegree.BCSHalting
open TracialMatrixQuotient (BSeq)
open TracialDenseBounds TracialHilbertAction
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open HilbertSubgroupProjection (act_mul)
open HilbertFixedProjection
open HaltingLCS.SpectralRoots
open scoped InnerProductSpace Topology

noncomputable section

theorem commuting_fixed_projection {G L : Type} [Group G] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L]
    (π : G →* L ≃ₗᵢ[ℂ] L) (H : Subgroup G) (A : L ≃ₗᵢ[ℂ] L)
    (h : ∀ g ∈ H, Commute A (π g)) (x : L) :
    A (HilbertSubgroupProjection.expectation π H x) =
      HilbertSubgroupProjection.expectation π H (A x) := by
  let P := HilbertSubgroupProjection.fixed π H
  symm
  change P.starProjection (A x) = A (P.starProjection x)
  have hcom (g : G) (hg : g ∈ H) (v : L) : A (π g v) = π g (A v) :=
    DFunLike.congr_fun (h g hg).eq v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro g hg
    rw [← hcom g hg, (P.starProjection_apply_mem x) g hg]
  · intro w hw
    have hpre : A.symm w ∈ P := by
      intro g hg
      apply A.injective
      rw [hcom g hg, A.apply_symm_apply, hw g hg]
    calc
      ⟪A x - A (P.starProjection x), w⟫_ℂ =
          ⟪A (x - P.starProjection x), A (A.symm w)⟫_ℂ := by rw [map_sub,A.apply_symm_apply]
      _ = ⟪x - P.starProjection x, A.symm w⟫_ℂ := A.inner_map_map _ _
      _ = 0 := P.starProjection_inner_eq_zero x _ hpre

variable {R I G B : Type} [Fintype R] [Fintype I] [Group G]
variable [Ring B] [CharP B 2] [Algebra (ZMod 2) B]
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]
variable (base need : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (T : R → RootFamily base (V := V)) (color : I → Fin 3)
variable [Parabolic.OrderedRoots I B G color]

abbrev augmentedDimension := dimensions base need
abbrev AugmentedL2 := L2 (dimensions base need) Ω

def reconstructionTuple : Seed ⊕ R → Units (dimensions base need) :=
  Sum.elim (auxiliaryTuple base need) (fun r => encoder base need (T r))

def auxIso (s : Seed) : AugmentedL2 base need Ω ≃ₗᵢ[ℂ] AugmentedL2 base need Ω :=
  completedUnitIso Ω (dimensions base need) (auxiliaryTuple base need s)

def encoderIso (r : R) : AugmentedL2 base need Ω ≃ₗᵢ[ℂ] AugmentedL2 base need Ω :=
  completedUnitIso Ω (dimensions base need) (encoder base need (T r))

def rootIso (r : R) (a : ∀ i, V i) : AugmentedL2 base need Ω ≃ₗᵢ[ℂ] AugmentedL2 base need Ω :=
  completedUnitIso Ω (dimensions base need) (rootSequence base need (T r) a)

def exactTracialAction (φ : G →* QuotUnits base Ω) :
    G →* (AugmentedL2 base need Ω ≃ₗᵢ[ℂ] AugmentedL2 base need Ω) :=
  (completedRep Ω (dimensions base need)).comp ((quotientAmplification base need Ω).comp φ)

def originalRootSeq (r : R) (a : ∀ i, V i) : Units base := fun i => (T r i (a i)).toMul

def originalRoot (r : R) (a : ∀ i, V i) : QuotUnits base Ω :=
  TracialUnitaryQuotient.q (↑Ω : Filter ℕ) base (originalRootSeq base T r a)

theorem rootIso_original (φ : G →* QuotUnits base Ω) (g : G) (r : R) (a : ∀ i, V i)
    (h : φ g = originalRoot base Ω T r a) :
    exactTracialAction base need Ω φ g = rootIso base need Ω T r a := by
  change completedRep Ω (dimensions base need) (quotientAmplification base need Ω (φ g)) = _
  rw [h, originalRoot, quotientAmplification_q]
  rfl

abbrev HGroup : Subgroup G := Parabolic.triangular (A := B) color

structure RootCoordinateInput (φ : G →* QuotUnits base Ω) (E : Submodule (ZMod 2) B) : Prop where
  presented_middle :
    ∃ ψ : HaltingLCS.SpectralRoots.SteinbergPresentation.Steinberg (Parabolic.Row color 1) B →* G,
      Parabolic.MiddlePresentation color ψ
  encoded_mem : ∀ r a, ∃ g ∈ HGroup (B := B) (G := G) color, φ g = originalRoot base Ω T r a
  middle : ∀ i j (hij : i ≠ j), color i = 1 → color j = 1 → ∀ b ∈ E,
    ∃ r a, φ (Parabolic.root i j hij b) = originalRoot base Ω T r a
  left : ∀ i j (hij : i ≠ j), color i = 0 → color j = 1 →
    ∃ r a, φ (Parabolic.root i j hij (1 : B)) = originalRoot base Ω T r a
  right : ∀ i j (hij : i ≠ j), color i = 1 → color j = 2 →
    ∃ r a, φ (Parabolic.root i j hij (1 : B)) = originalRoot base Ω T r a

theorem exact_H_displacement (φ : G →* QuotUnits base Ω) (E : Submodule (ZMod 2) B)
    (hq : 3 ≤ Fintype.card (Parabolic.Row color 1))
    (hLast : Fintype.card (Parabolic.Row color 2) = 1)
    (hOne : (1 : B) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set B) = ⊤)
    (hRepr : RootCoordinateInput base Ω T color φ E)
    (x : AugmentedL2 base need Ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hMove : ∀ r a, ‖rootIso base need Ω T r a x - x‖ ≤ δ) :
    let n := Fintype.card (Parabolic.Row color 0)
    let q := Fintype.card (Parabolic.Row color 1)
    ‖x - HilbertSubgroupProjection.expectation (exactTracialAction base need Ω φ)
      (HGroup (B := B) color) x‖ ≤ Parabolic.budget n q * δ := by
  obtain ⟨ψ,hψ⟩ := hRepr.presented_middle
  have h := Parabolic.triangular_bounds_complex color ψ hψ E hq hLast hOne hGen
    (exactTracialAction base need Ω φ) x δ hδ
    (fun i j hij hi hj b hb => by
      obtain ⟨r,a,he⟩ := hRepr.middle i j hij hi hj b hb
      rw [rootIso_original base need Ω T φ _ r a he]
      exact hMove r a)
    (fun i j hij hi hj => by
      obtain ⟨r,a,he⟩ := hRepr.left i j hij hi hj
      rw [rootIso_original base need Ω T φ _ r a he]
      exact hMove r a)
    (fun i j hij hi hj => by
      obtain ⟨r,a,he⟩ := hRepr.right i j hij hi hj
      rw [rootIso_original base need Ω T φ _ r a he]
      exact hMove r a)
  simpa only [Submodule.starProjection_orthogonal_val, HilbertSubgroupProjection.expectation, HGroup] using h.2

theorem auxiliary_projection_covariance (φ : G →* QuotUnits base Ω) (s : Seed)
    (x : AugmentedL2 base need Ω) :
    auxIso base need Ω s (HilbertSubgroupProjection.expectation (exactTracialAction base need Ω φ)
      (HGroup (B := B) color) x) =
      HilbertSubgroupProjection.expectation (exactTracialAction base need Ω φ)
        (HGroup (B := B) color) (auxIso base need Ω s x) := by
  apply commuting_fixed_projection
  intro g _
  exact ((quotientAmplification_commutes_auxiliary base need Ω (φ g) s).symm.map
    (completedRep Ω (dimensions base need)))

theorem actual_joint_gap (φ : G →* QuotUnits base Ω) (E : Submodule (ZMod 2) B)
    (hq : 3 ≤ Fintype.card (Parabolic.Row color 1))
    (hLast : Fintype.card (Parabolic.Row color 2) = 1)
    (hOne : (1 : B) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set B) = ⊤)
    (hRepr : RootCoordinateInput base Ω T color φ E)
    (hCard : ∀ i, Fintype.card (V i) ≤ need i) :
    let A := auxIso base need Ω
    let K := encoderIso base need Ω T
    let π := exactTracialAction base need Ω φ
    let H := HGroup (B := B) color
    let C := CompletedTupleGlue.jointFixed A π H
    let cH := Parabolic.budget (Fintype.card (Parabolic.Row color 0))
      (Fintype.card (Parabolic.Row color 1))
    CompletedTupleGlue.tupleFixed A K = C ∧
      ∀ x, ‖x - C.starProjection x‖ ^ 2 ≤
        (432 + 2 * cH * (1 + 2 * 432)) ^ 2 * CompletedTupleGlue.tupleEnergy A K x := by
  classical
  let dim := dimensions base need
  let A := auxIso base need Ω
  let K := encoderIso base need Ω T
  let π := exactTracialAction base need Ω φ
  let H := HGroup (B := B) color
  let cH := Parabolic.budget (Fintype.card (Parabolic.Row color 0))
    (Fintype.card (Parabolic.Row color 1))
  let D : Set (L2 dim Ω) := Set.range (dense dim Ω)
  let Y (x : D) := dense dim Ω (auxiliaryProjectionSeq base need x.property.choose)
  have hD : Dense D := by
    apply Dense.mono _ (UniformSpace.Completion.denseRange_coe : DenseRange
      (fun x : TracialHilbertAction.E dim Ω => (x : UniformSpace.Completion (TracialHilbertAction.E dim Ω))))
    rintro _ ⟨x,rfl⟩
    obtain ⟨X,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨X,rfl⟩
  have hY (x : D) : Y x ∈ CompletedTupleGlue.auxFixed A := by
    apply (mem_fixedSubspace_iff _ _).mpr
    intro s
    let X := x.property.choose
    change completedConj dim Ω (auxiliaryTuple base need s)
      (dense dim Ω (auxiliaryProjectionSeq base need X)) = dense dim Ω (auxiliaryProjectionSeq base need X)
    rw [← dense_sequenceConj, auxiliaryProjectionSeq_conj_fixed]
  have hA (x : D) : ‖(x : L2 dim Ω) - Y x‖ ≤ (432 : ℝ) *
      Real.sqrt (CompletedTupleGlue.auxEnergy A x) := by
    have hE : 0 ≤ CompletedTupleGlue.auxEnergy A x :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hE]
    rw [← x.property.choose_spec]
    exact completed_auxiliary_gap_dense base need Ω x.property.choose
  have hLower (x : D) (r : R) (a : ∀ i, V i) :
      ‖rootIso base need Ω T r a (Y x) - Y x‖ ≤ 2 * ‖K r (Y x) - Y x‖ :=
    completed_encoder_lower base need Ω hCard (T r) x.property.choose a
  have hUpper (x : D) (r : R) :
      ∃ a : ∀ i, V i, ‖K r (Y x) - Y x‖ ≤ ‖rootIso base need Ω T r a (Y x) - Y x‖ :=
    completed_encoder_upper base need Ω (T r) x.property.choose
  have hRootFix (x : L2 dim Ω) (hx : x ∈ CompletedTupleGlue.groupFixed π H) (r : R) (a : ∀ i, V i) :
      rootIso base need Ω T r a x = x := by
    obtain ⟨g,hg,he⟩ := hRepr.encoded_mem r a
    rw [← rootIso_original base need Ω T φ g r a he]
    exact hx g hg
  have hCov := auxiliary_projection_covariance (B := B) base need Ω color φ
  have hH := exact_H_displacement base need Ω T color φ E hq hLast hOne hGen hRepr
  exact ⟨CompletedTupleGlue.tupleFixed_exact A K (rootIso base need Ω T) π H D Y 432 cH
      (by positivity) hD hY hA hLower hUpper hRootFix hCov hH,
    CompletedTupleGlue.joint_gap A K (rootIso base need Ω T) π H D Y 432 cH
      (by positivity) hD hY hA hLower hCov hH⟩

theorem reconstructionTuple_fixed :
    fixedSubspace (isoFamily (dimensions base need) Ω (reconstructionTuple base need T)) =
      CompletedTupleGlue.tupleFixed (auxIso base need Ω) (encoderIso base need Ω T) := by
  let dim := dimensions base need
  let U := reconstructionTuple base need T
  have hIso (j : Seed ⊕ R) (x : L2 dim Ω) :
      completedUnitIso Ω dim (U j) x =
        CompletedTupleGlue.tuple (auxIso base need Ω) (encoderIso base need Ω T) j x := by
    cases j <;> rfl
  ext x
  rw [mem_fixedSubspace_iff, mem_fixedSubspace_iff]
  constructor
  · intro h j
    exact (hIso j x).symm.trans (h (.inl j))
  · intro h j
    cases j with
    | inl j => exact (hIso j x).trans (h j)
    | inr j =>
      let Q := TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim
      let π := completedRep Ω dim
      change π (Q ((U j)⁻¹)) x = x
      have hF : π (Q (U j)) x = x := (hIso j x).trans (h j)
      rw [map_inv Q]
      apply (π (Q (U j))).injective
      rw [← act_mul, mul_inv_cancel, hF, map_one]
      rfl

theorem reconstructionTuple_energy (x : AugmentedL2 base need Ω) :
    completedEnergy (dimensions base need) Ω (reconstructionTuple base need T) x =
      CompletedTupleGlue.tupleEnergy (auxIso base need Ω) (encoderIso base need Ω T) x /
        (4 * (Fintype.card (Seed ⊕ R) : ℝ)) := by
  unfold completedEnergy CompletedTupleGlue.tupleEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases j <;> rfl

theorem completed_fixed_iff_commute (dim : ℕ → ℕ) (u : QuotUnits dim Ω)
    (x : TracialMatrixQuotient.RingQuotient dim Ω) :
    completedRep Ω dim u (coeL2 dim Ω x) = coeL2 dim Ω x ↔
      Commute (TracialQuotientAction.embedUnits dim Ω u).val x := by
  have hAct : completedRep Ω dim u (coeL2 dim Ω x) =
      coeL2 dim Ω (TracialQuotientAction.exactAction dim Ω (MonoidHom.id (QuotUnits dim Ω)) u x) :=
    action_coe dim Ω (MonoidHom.id (QuotUnits dim Ω)) u x
  rw [hAct]
  have hInj : Function.Injective (coeL2 dim Ω) := UniformSpace.Completion.coe_injective _
  rw [hInj.eq_iff]
  exact TracialActionGeometry.inner_fixed_iff_commute _ _

def actualJointCommutant (φ : G →* QuotUnits base Ω)
    (x : TracialMatrixQuotient.RingQuotient (dimensions base need) Ω) : Prop :=
  (∀ s : Seed, Commute
    (TracialMatrixQuotient.q (dimensions base need) Ω
      (TracialMatrixQuotient.unitaryMatrix (dimensions base need) (auxiliaryTuple base need s))) x) ∧
  ∀ g ∈ HGroup (B := B) color, Commute
    (TracialQuotientAction.embedUnits (dimensions base need) Ω (quotientAmplification base need Ω (φ g))).val x

theorem actualJointCommutant_iff_tuple (φ : G →* QuotUnits base Ω) (E : Submodule (ZMod 2) B)
    (hq : 3 ≤ Fintype.card (Parabolic.Row color 1))
    (hLast : Fintype.card (Parabolic.Row color 2) = 1)
    (hOne : (1 : B) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set B) = ⊤)
    (hRepr : RootCoordinateInput base Ω T color φ E)
    (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (x : TracialMatrixQuotient.RingQuotient (dimensions base need) Ω) :
    actualJointCommutant (B := B) base need Ω color φ x ↔
      ∀ j : Seed ⊕ R, Commute
        (TracialMatrixQuotient.q (dimensions base need) Ω
          (TracialMatrixQuotient.unitaryMatrix (dimensions base need) (reconstructionTuple base need T j))) x := by
  let dim := dimensions base need
  let y := coeL2 dim Ω x
  have ⟨hF, _⟩ := actual_joint_gap base need Ω T color φ E hq hLast hOne hGen hRepr hCard
  have hQ (u : Units dim) : completedUnitIso Ω dim u y = y ↔
      Commute (TracialMatrixQuotient.q dim Ω (TracialMatrixQuotient.unitaryMatrix dim u)) x :=
    completed_fixed_iff_commute Ω dim (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u) x
  have hleft : actualJointCommutant (B := B) base need Ω color φ x ↔
      y ∈ CompletedTupleGlue.jointFixed (auxIso base need Ω) (exactTracialAction base need Ω φ)
        (HGroup (B := B) color) := by
    rw [Submodule.mem_inf, mem_fixedSubspace_iff, HilbertSubgroupProjection.mem_fixed]
    exact and_congr (forall_congr' fun s => (hQ (auxiliaryTuple base need s)).symm)
      (forall_congr' fun g => forall_congr' fun _ =>
        (completed_fixed_iff_commute Ω dim (quotientAmplification base need Ω (φ g)) x).symm)
  rw [hleft, ← hF, mem_fixedSubspace_iff]
  exact forall_congr' fun j => by
    cases j <;> exact hQ _

theorem reconstructionTuple_spectral_input (φ : G →* QuotUnits base Ω) (E : Submodule (ZMod 2) B)
    (hq : 3 ≤ Fintype.card (Parabolic.Row color 1))
    (hLast : Fintype.card (Parabolic.Row color 2) = 1)
    (hOne : (1 : B) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set B) = ⊤)
    (hRepr : RootCoordinateInput base Ω T color φ E)
    (hCard : ∀ i, Fintype.card (V i) ≤ need i) :

    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ (fixedSubspace (isoFamily (dimensions base need) Ω (reconstructionTuple base need T)))ᗮ,
        κ * ‖x‖ ^ 2 ≤ completedEnergy (dimensions base need) Ω (reconstructionTuple base need T) x := by
  let dim := dimensions base need
  let q := (Fintype.card (Seed ⊕ R) : ℝ)
  let cH := Parabolic.budget (Fintype.card (Parabolic.Row color 0))
    (Fintype.card (Parabolic.Row color 1))
  let c := (432 + 2 * cH * (1 + 2 * 432)) ^ 2
  let κ := (1 + 4*q*c)⁻¹
  have hC : 0 ≤ c := sq_nonneg _
  have hq' : 0 < q := by dsimp [q]; rw [Fintype.card_sum, seed_card]; positivity
  have hK : 0 < 1 + 4*q*c := by positivity
  have hKR : κ ≤ 1 := (inv_le_one₀ hK).mpr (le_add_of_nonneg_right (by positivity))
  refine ⟨κ, inv_pos.mpr hK, hKR, ?_⟩
  intro x hx
  have ⟨hFixed,hgap⟩ := actual_joint_gap base need Ω T color φ E hq hLast hOne hGen hRepr hCard
  change x ∈ (fixedSubspace (isoFamily dim Ω (reconstructionTuple base need T)))ᗮ at hx
  rw [reconstructionTuple_fixed, hFixed] at hx
  have hzero := (Submodule.starProjection_apply_eq_zero_iff _).mpr hx
  have h := hgap x
  rw [hzero, sub_zero] at h
  change κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω (reconstructionTuple base need T) x
  rw [reconstructionTuple_energy]
  let s := CompletedTupleGlue.tupleEnergy (auxIso base need Ω) (encoderIso base need Ω T) x
  change κ * ‖x‖ ^ 2 ≤ s / (4 * q)
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change ‖x‖ ^ 2 ≤ c * s at h
  change (1 + 4*q*c)⁻¹ * ‖x‖ ^ 2 ≤ s / (4*q)
  rw [inv_mul_eq_div]
  apply (div_le_div_iff₀ hK (show 0 < 4 * q by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 4 * q by positivity)
  nlinarith only [hmul, hs]

end

end HaltingLCS.AuxiliaryGap
