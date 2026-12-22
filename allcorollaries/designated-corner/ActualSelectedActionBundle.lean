import ActualSelectedDiagonalCore
import ActualSelectedL2Ergodicity
import ActualSelectedOldSigns

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open scoped Matrix.Norms.Frobenius Topology

/-! Exact Section 8 action data on the previously selected corner, using
the concrete diagonal subgroup of the same input as finite extraction. -/
namespace HaltingLCS.ActualSelectedBlock

open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.AuxiliaryGap.Parabolic
open HaltingLCS.ActualCornerErrors HaltingLCSExtendInput HaltingLCSExtendWords.Base HaltingLCSExtendSplits
open TracialMatrixQuotient TracialQuotientAction TracialCenterSignModule TracialPolarErgodic
open TracialHilbertAction TracialCenterInvariantL2 HilbertSubgroupProjection
open CornerBasisTransfer CornerWordTransport CornerExpectationCoordinates
open CenterMaskedRankModel CenterMaskedInternalRankModel CenterRankClassAlgebra
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterCornerAtoms
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedAlmostErgodic
open LocalCenterNormalizer

noncomputable section

variable {J H K₀ : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable [∀ i, Fintype (H i)] [∀ i, Nonempty (H i)]
variable [∀ i, Fintype (K₀ i)] [∀ i, Nonempty (K₀ i)]
variable (d : ℕ → ℕ) [∀ i, Nonempty (Fin (d i))]
variable (n m : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i, Model (n i) (m i) ≃⋆ₐ[ℂ] M d i)
variable (F : ∀ i, Finset (J i))
local notation "s" => fun i : ℕ => cutBits (F i)
local notation "A₀" => fun i : ℕ => fullAtoms (n i) (m i) (T i)
local notation "Q" => fun i : ℕ => cutAmbient (n i) (m i) (s i) (T i)
variable (B : ∀ i, CornerCoordinates (cutAmbient (n i) (m i) (cutBits (F i)) (T i)))
variable (Ω : Ultrafilter ℕ)
variable (V : ∀ i, H i → CornerUnitary (cutAmbient (n i) (m i) (cutBits (F i)) (T i)))
local notation "dd" => fun i : ℕ => rank (B i)
local notation "GG" => TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) dd
local notation "C" => relativeCommutant B V (Ω : Filter ℕ)
local notation "η" => embedUnits dd (Ω : Filter ℕ)
local notation "Z" => oldAtoms d n m s T B

variable {r : ℕ} (hr : 4 < r)
variable {S E K : Type} [AddCommGroup E] [Module (ZMod 2) E]
variable (A : Input (manuscriptGeometry r hr) S E
  (TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) (fun i => rank (B i))))
variable (D : Set (BinaryAlgebra S))
variable (aux : K → TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) (fun i => rank (B i)))
local notation "P" => diagonalSubgroup r hr A

local instance binaryChar : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

/-- The exact same diagonal subgroup used to construct the binary lift
acts on the original transported center atom signs, has scalar L² fixed
points there, and contains none of the analytic slack in its marker roots. -/
theorem actual_selected_diagonal_action_bundle
    (U : ∀ i, K₀ i → unitary (Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (W : ∀ i, K₀ i → CornerUnitary
      (cutAmbient (n i) (m i) (cutBits (F i)) (T i)))
    (hLoc : ∀ x : RingQuotient dd (Ω : Filter ℕ), x ∈ C ↔ ∃ X : BSeq dd,
      (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (m i) (T i)) ∧
      TracialMatrixQuotient.q dd (Ω : Filter ℕ) X = x)
    (hGroup : let _ := ParabolicFromExtension.orderedRoots A
      C = unitCentralizer (Subgroup.map η (selectedJointHGroup (r := r) D aux)))
    (hOne : 1 ∈ D) (hGen : Algebra.adjoin (ZMod 2) D = ⊤)
    (hAux : ∀ t (i j : Index r) (hij : i ≠ j) (a : BinaryAlgebra S),
      (PPair i j ∨ GermRootCoordinates.HPair i j) → a ∈ D →
      Commute (ParabolicFromExtension.root A i j hij a) (aux t))
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hTr : ∀ i, 0 < (Q i).trace.re) {κ : ℝ} (hκ : 0 < κ)
    (hExp : ∀ᶠ i in (Ω : Filter ℕ),
      Expands (μ (A₀ i)) (fun E₀ => boundary (w (A₀ i) (U i)) (cutBits E₀)) κ (F i))
    (hExit : Tendsto (fun i => boundary (w (A₀ i) (U i)) (cutBits (F i)) /
      cutMass (μ (A₀ i)) (cutBits (F i))) Ω (𝓝 0))
    (p : ℕ → ℝ) (hp : Tendsto p Ω (𝓝 0))
    (hPolar : ∀ (i : ℕ) (u : K₀ i), ‖(U i u : Matrix (Fin (d i)) (Fin (d i)) ℂ) * Q i -
      (W i u).val‖ / Real.sqrt (Q i).trace.re ≤ p i)
    (hTable : ∀ u : ∀ i, K₀ i, ∃ g : P, (P).subtype g =
      TracialUnitaryQuotient.q (Ω : Filter ℕ) dd (fun i => cornerUnitary (B i) (W i (u i)))) :
    PreservesSigns dd Ω Z (P).subtype ∧
    (centerSpace dd Ω Z ⊓ fixed (tracialIso dd Ω (P).subtype) ⊤ ≤ ℂ ∙ coeL2 dd Ω 1) ∧
    ∀ i : Fin r, (A.toBase.poly
      (ParabolicFromExtension.allowed (top_ne_spareLast i)
        (by change (0 : Fin 3) ≤ 2; decide)) (1 : BinaryAlgebra S)).toMul ∈
      signSubgroup dd (Ω : Filter ℕ) Z := by
  let _ := ParabolicFromExtension.orderedRoots A
  have hDP : P = selectedPGroup (r := r) (G := GG) D :=
    (actual_diagonal_eq_first_block A).trans (selected_original_P_eq_block hr D hOne hGen).symm
  have hN (g : P) (x : RingQuotient dd (Ω : Filter ℕ)) (hx : x ∈ C) :
      exactAction dd Ω (P).subtype g x ∈ C := by
    have hg : g.val ∈ selectedPGroup (r := r) (G := GG) D := by
      rw [← hDP]
      exact g.property
    have hM := (selected_P_normalizes_actual_commutant D aux η C hGroup hr hOne hGen
      (fun k i j hij a h ha => hAux k i j hij a (Or.inl h) ha) g.val hg).1
    exact hM hx
  have hPres : PreservesSigns dd Ω Z (P).subtype :=
    action_preserves_selected_signs d n m s T B V Ω (P).subtype hLoc hN
  refine ⟨hPres,?_,?_⟩
  · exact selected_L2_center_ergodic Ω A₀ F B U W (P).subtype hΩ hPres
      hTr hκ hExp hExit p hp hPolar hTable
  · intro i
    rw [← ParabolicFromExtension.root_eq_poly A (top_ne_spareLast i)
      (by change (0 : Fin 3) ≤ 2; decide)]
    change (spareColumn i (1 : BinaryAlgebra S) : GG) ∈ _
    apply selected_center_involution_is_old_sign d n m s T B Ω C
      (masked_rank_model d n m s T B V Ω hLoc)
    · exact spare_column_square i (1 : BinaryAlgebra S)
    · exact spare_column_in_actual_selected_center D aux η C hGroup hr hOne hGen
        (fun k x y hxy a h ha => hAux k x y hxy a (Or.inr h) ha) i 1

end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.actual_selected_diagonal_action_bundle
