module

public import Papers.LowTotalDegree.BCSHalting.EJDiagonalAssembly
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockTransport
import Mathlib.Tactic

/-! Reduction of the exact relative movement premise in EJ (6.2)
to the rectangular additive subgroup and its row and column
generators. The reduction uses the genuine reindexing map; it
does not posit any additional representation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRelativeBridge

open CorrectedCodeMatrixAction EJElementaryBlocks EJDiagonalAssembly EJKazhdanScalars
open EJKassabovRectangularAction MatrixBlockTransport MatrixMachineWitness
open FiniteMatrixSpecialization
open HilbertSubgroupProjection

variable {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Ring R]

theorem reindex_elementary_le (e : I ≃ J) :
    (elementary I R).map (unitsReindex e) ≤ elementary J R := by
  unfold elementary
  rw [MonoidHom.map_closure]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨w, ⟨i, j, hij, a, rfl⟩, rfl⟩
  rw [unitsReindex_transvection]
  exact Subgroup.subset_closure ⟨e i, e j, e.injective.ne hij, a, rfl⟩

def reindexElem (e : I ≃ J) : elementary I R →* elementary J R :=
  ((unitsReindex e).comp (elementary I R).subtype).codRestrict _
    (fun g => reindex_elementary_le e ⟨g.val, g.property, rfl⟩)

theorem reindexElem_root (e : I ≃ J) (i j : I) (hij : i ≠ j) (a : R) :
    reindexElem e (root i j hij a) = root (e i) (e j) (e.injective.ne hij) a :=
  Subtype.ext (unitsReindex_transvection e hij a)

variable (color : I → Fin 3)

abbrev Part (b : Fin 3) := {i : I // color i = b}
abbrev Rest (b : Fin 3) := {i : I // color i ≠ b}

def splitColor (b : Fin 3) : Part color b ⊕ Rest color b ≃ I :=
  Equiv.Set.sumCompl {i : I | color i = b}

def liftedRectangle (b : Fin 3) :
    Multiplicative (Matrix (Part color b) (Rest color b) A) →* elementary I A :=
  (reindexElem (splitColor color b)).comp upperMap

theorem block_le_liftedRectangle {b c : Fin 3} (hbc : b ≠ c) :
    block (A := A) color b c ≤ (liftedRectangle color b).range := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨i, j, hij, a, hi, hj, rfl⟩
  let i' : Part color b := ⟨i, hi⟩
  let j' : Rest color b := ⟨j, fun he => hbc (he.symm.trans hj)⟩
  refine ⟨Multiplicative.ofAdd (Matrix.single i' j' a), ?_⟩
  change reindexElem (splitColor color b) (upper (Matrix.single i' j' a)) = _
  rw [upper_single, reindexElem_root]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (v : H)

/-- A local statement of the remaining Kassabov estimate, on the
actual split rectangular additive subgroup. -/
def RectangularRelative (b : Fin 3) : Prop :=
  let u := U.comp (reindexElem (splitColor color b))
  ∀ δ : ℝ,
    (∀ s : SigmaIndex (Part color b ⊕ Rest color b), move u v (sigma s) ≤ δ) →
    ∀ B : Matrix (Part color b) (Rest color b) A,
      move u v (upper B) ≤ relativeFactor (Fintype.card (Part color b ⊕ Rest color b)) * δ

theorem relative_of_rectangular
    (hLocal : ∀ b, RectangularRelative color U v b) : RelativeMovement color U v := by
  intro δ hGen b c hbc g hg
  have hB := block_le_liftedRectangle color hbc hg
  obtain ⟨B, rfl⟩ := hB
  have hC := Fintype.card_congr (splitColor color b)
  rw [← hC]
  apply hLocal b δ _ B.toAdd
  intro s
  let e := splitColor color b
  let t : SigmaIndex I :=
    (⟨(e s.1.val.1, e s.1.val.2), e.injective.ne s.1.property⟩, s.2)
  have he : reindexElem e (sigma s) = sigma t := by
    exact reindexElem_root e _ _ _ _
  change move U v (reindexElem e (sigma s)) ≤ δ
  rw [he]
  exact hGen t

/-- Only the uniform finite-cutoff estimate for the rectangular
representation remains: no weak limit, scalar specialization,
or rank-dependent group identification is left implicit. -/
theorem rectangular_of_cutoff [CompleteSpace H] (b : Fin 3)
    (hFinite :
      let u := U.comp (reindexElem (splitColor color b))
      ∀ δ : ℝ,
        (∀ s : SigmaIndex (Part color b ⊕ Rest color b), move u v (sigma s) ≤ δ) →
        ∀ N, ‖(fixed u (EJKassabovCutoffLimit.cutoff N))ᗮ.starProjection v‖ ≤
          (relativeFactor (Fintype.card (Part color b ⊕ Rest color b)) / 2) * δ) :
    RectangularRelative color U v b := by
  let u := U.comp (reindexElem (splitColor color b))
  intro δ hgen B
  have hB : upper B ∈ EJKassabovCutoffLimit.allTranslations :=
    ⟨Multiplicative.ofAdd B, rfl⟩
  have h := EJKassabovCutoffLimit.all_translation_move_le u v _
    (hFinite δ hgen) (upper B) hB
  calc
    _ ≤ 2 * ((relativeFactor (Fintype.card (Part color b ⊕ Rest color b)) / 2) * δ) := h
    _ = _ := by ring

end Papers.LowTotalDegree.BCSHalting.EJKassabovRelativeBridge
