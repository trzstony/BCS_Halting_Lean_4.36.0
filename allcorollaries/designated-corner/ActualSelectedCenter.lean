import ActualSelectedRelativeCommutant
import Papers.LowTotalDegree.BCSHalting.CenterRankClassFixedComplex
import Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic

set_option autoImplicit false

/-! The center of the actual selected relative commutant is the internal
coefficient algebra of precisely the retained rank atoms. -/
namespace HaltingLCS.ActualSelectedBlock

open Matrix Filter Finset
open Papers.LowTotalDegree.BCSHalting
open CenterMaskedRankModel CenterMaskedInternalRankModel CenterRankClassInternal
open CenterRankClassComplex CenterRankClassFixedComplex
open CornerBasisTransfer CornerWordTransport CornerExpectationCoordinates
open CenterSignRounding CenterRankClassAlgebra
open TracialMatrixQuotient TracialQuotientAction TracialCenterMeanCoefficients TracialCenterInvariantL2
open LocalCenterNormalizer
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

noncomputable section

variable {J S : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (d : ℕ → ℕ) (n r : ∀ i, J i → ℕ) (s : ∀ i, J i → Bool)
variable (T : ∀ i, CenterMaskedRankModel.Model (n i) (r i) ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)
variable (B : ∀ i, CornerCoordinates (cutAmbient (n i) (r i) (s i) (T i)))
variable (V : ∀ i, S i → CornerUnitary (cutAmbient (n i) (r i) (s i) (T i)))
variable (Ω : Ultrafilter ℕ)

local notation "D" => cutDim B
local notation "C" => relativeCommutant B V (Ω : Filter ℕ)
local notation "L" => fun i => nLive (n i) (s i)
local notation "R" => fun i => rLive (r i) (s i)
local notation "W" => rankTransport d n r s T B

theorem masked_rank_model
    (hLocal : ∀ x, x ∈ C ↔ ∃ X : BSeq D,
      (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
      TracialMatrixQuotient.q D Ω X = x) :
    HasInternalRankModel D L R W (Ω : Filter ℕ) C :=
  internal_of_up d n r s T B Ω C hLocal

variable [∀ i j, NeZero (n i j)]

theorem selected_center_iff_retained_coefficients
    (hLocal : ∀ x, x ∈ C ↔ ∃ X : BSeq D,
      (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
      TracialMatrixQuotient.q D Ω X = x)
    (x : RingQuotient D (Ω : Filter ℕ)) :
    x ∈ centerIn C ↔ ∃ (Y : BSeq D) (f : ∀ i, Marked (s i) → ℂ),
      TracialMatrixQuotient.q D Ω Y = x ∧ ∀ i,
      Y.val i = ∑ j, f i j • (A D L R W i).p j := by
  let (i : ℕ) (j : Marked (s i)) : NeZero (nLive (n i) (s i) j) :=
    inferInstanceAs (NeZero (n i j.val))
  exact center_iff_complex_coordinate D L R W Ω C
    (masked_rank_model d n r s T B V Ω hLocal) x

omit [∀ i j, NeZero (n i j)] in
theorem retained_box_masked_form
    (Y : BSeq D) (hY : ∀ i, coefficientBox D (A D L R W) i (Y.val i)) :
    ∃ f : ∀ i, J i → ℝ, (∀ i j, |f i j| ≤ 1) ∧
      (∀ i j, s i j = false → f i j = 0) ∧
      ∀ i, Y.val i = CornerCoordinateMatrix.coords (B i) (form (fullAtoms (n i) (r i) (T i)) (f i)) := by
  choose g hg hRep using hY
  let f (i : ℕ) (j : J i) : ℝ := if h : s i j = true then g i ⟨j,h⟩ else 0
  have hf (i : ℕ) (j : J i) : |f i j| ≤ 1 := by
    by_cases h : s i j = true <;> simp [f, h, hg]
  have hOff (i : ℕ) (j : J i) (h : s i j = false) : f i j = 0 := by simp [f, h]
  refine ⟨f,hf,hOff,?_⟩
  intro i
  let Z := oldAtoms d n r s T B
  have hMatches (i : ℕ) (j : Marked (s i)) : (A D L R W i).p j = (Z i).p j.val :=
    atom_matches (n i) (r i) (s i) (T i) (B i) j
  have hZero (i : ℕ) (j : J i) (hj : s i j = false) : (Z i).p j = 0 :=
    unmarked_zero (n i) (r i) (s i) (T i) (B i) j hj
  have hre : (fun j : Marked (s i) => f i j.val) = g i := by
    funext j
    simp [f, j.property]
  rw [hRep i, ← hre, CenterMaskedSignSubgroup.form_restrict D s Z (A D L R W) hMatches hZero]
  rw [show form (Z i) (f i) = CornerCoordinateMatrix.coords (B i)
      (form (fullAtoms (n i) (r i) (T i)) (fun j => if s i j then f i j else 0)) from
    CenterCornerAtoms.form_transport_mask (fullAtoms (n i) (r i) (T i)) (s i) (B i) (f i)]
  congr 2
  funext j
  cases h : s i j <;> simp [h, hOff]

omit [∀ i j, NeZero (n i j)] in
/-- A two-way normalizer of the exact selected relative commutant
preserves its entire center. It is not necessary for the finite polar
matrices to preserve the finite center pointwise. -/
theorem action_preserves_selected_center {G : Type} [Group G]
    (φ : G →* TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) D)
    (hN : ∀ g x, x ∈ C → exactAction D Ω φ g x ∈ C) (g : G) :
    Set.MapsTo (exactAction D Ω φ g) (centerIn C) (centerIn C) := by
  apply maps_center C (exactAction D Ω φ g) (hN g)
  intro x hx
  have hi := hN g⁻¹ x hx
  rw [map_inv] at hi
  exact hi


/-- The same rank model makes the exact action on the old selected
atoms preserve its sign subgroup, so the selected center has the
Hilbert-space action used by the correction argument. -/
theorem action_preserves_selected_signs {G : Type} [Group G]
    (φ : G →* TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) D)
    (hLocal : ∀ x, x ∈ C ↔ ∃ X : BSeq D,
      (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
      TracialMatrixQuotient.q D Ω X = x)
    (hN : ∀ g x, x ∈ C → exactAction D Ω φ g x ∈ C) :
    PreservesSigns D Ω (oldAtoms d n r s T B) φ :=
  preserves_old_signs d n r s T B Ω C φ hLocal hN

end
end HaltingLCS.ActualSelectedBlock
