module

public import Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicKazhdan
import Mathlib.Tactic

/-! Decidable word equality for every allowed transported P_U.
The coordinate checker is unchanged by simultaneous binary conjugation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicWords

open Matrix MatrixMachineWitness MatrixGroupGeneration
open MatrixMachineSubgroups (topEmbed topEmbed_single)
open MatrixBlockTransport MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open CorrectedCodeMatrixAction ElementaryBlockColumns
open BinaryAdaptedCoordinates BinarySpanTransport BinarySpanAngle
open ManuscriptStructureParabolicGeometry ManuscriptStructureParabolicKazhdan
open PrimitiveMatrixWord HilbertSubgroupProjection ManuscriptStructurePropertyT
open HaltingGroupWitness (Word value value_cons value_nil)

variable (n : ℕ)

abbrev IndexSet (D : List (Fin (n + 3))) : Set (Fin (n + 3)) := {i | i ∈ D}

instance outsideLetterPrimcodable (D : List (Fin (n + 3))) :
    Primcodable (OutsideLetter (IndexSet n D)) :=
  Primcodable.subtype ⟨inferInstance, Primrec.dom_finite _⟩

/-- An executable list of the literal permitted positions and coefficients. -/
def coordinateList (D : List (Fin (n + 3))) : List (PLetter n) :=
  (Encodable.sortedUniv (PLetter n)).filter fun s => decide (s.1.val.2 ∉ D)

theorem coordinateList_exact (D : List (Fin (n + 3))) (s : PLetter n) :
    s ∈ coordinateList n D ↔ s.1.val.2 ∉ D := by
  simp [coordinateList, Encodable.mem_sortedUniv]

/-- The finite generator-list routine is primitive recursive in the
coordinate membership list. -/
theorem coordinateList_rec (n : ℕ) : Primrec (coordinateList n) := by
  have hm : PrimrecRel (fun (D : List (Fin (n + 3))) j => j ∈ D) := by
    refine ((Primrec.eq (α := Fin (n + 3))).exists_mem_list).of_eq ?_
    intro D j
    simp
  exact PrecisionGateComputability.filter_rec _ _ (Primrec.const _)
    (hm.not.decide.comp Primrec.fst
      ((Primrec.dom_finite fun s : PLetter n => s.1.val.2).comp Primrec.snd)).to₂

def coordinateLabel (D : List (Fin (n + 3))) :
    OutsideLetter (IndexSet n D) → Letter n := fun s => pLabel n s.val

private theorem topEmbed_inj (n : ℕ) : Function.Injective (topEmbed n) := by
  intro g h he
  apply Units.ext
  have h₀ := (reindexRingEquiv A (split n)).injective (congrArg Units.val he)
  ext i j
  exact congrArg (fun M : Matrix (Fin (n + 3) ⊕ (Fin 4 ⊕ Unit))
    (Fin (n + 3) ⊕ (Fin 4 ⊕ Unit)) A => M (.inl i) (.inl j)) h₀

private def rootWordEmbed (D : List (Fin (n + 3))) :
    outside (A := A) (IndexSet n D) →* G n :=
  ((topEmbed n).comp (elementary (Fin (n + 3)) A).subtype).comp
    (outside (A := A) (IndexSet n D)).subtype

private theorem rootWordEmbed_inj (D : List (Fin (n + 3))) :
    Function.Injective (rootWordEmbed n D) :=
  (topEmbed_inj n).comp (Subtype.val_injective.comp Subtype.val_injective)

private theorem rootWordEmbed_letter (D : List (Fin (n + 3)))
    (s : OutsideLetter (IndexSet n D)) :
    rootWordEmbed n D (outsideGenerator (IndexSet n D) s) = letter n (coordinateLabel n D) s := by
  change topEmbed n (FiniteMatrixSpecialization.transvectionUnit s.val.1.val.1 s.val.1.val.2
    s.val.1.property (coeff (FreeAlgebra.ι (ZMod 2)) s.val.2)) = _
  rw [topEmbed_single]
  rfl

private theorem value_hom {G H S : Type} [Group G] [Group H]
    (g : S → G) (f : G →* H) (w : Word S) :
    f (value g w) = value (fun s => f (g s)) w := by
  induction w with
  | nil => simp [value_nil]
  | cons a w ih =>
    rcases a with ⟨s, b⟩
    cases b <;> simp [value_cons, ih]

def transportedWord (D : List (Fin (n + 3)))
    (U : Submodule (ZMod 2) (Columns (I := Fin (n + 3))))
    (M : (Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2))ˣ)
    (hU : (coordinateSpan (IndexSet n D)).map (linearOfUnit M).toLinearMap = U)
    (w : Word (OutsideLetter (IndexSet n D))) : spanStabilizer (A := A) U :=
  spanTransport (IndexSet n D) U M hU (value (outsideGenerator (IndexSet n D)) w)

theorem transported_word_problem (D : List (Fin (n + 3)))
    (U : Submodule (ZMod 2) (Columns (I := Fin (n + 3))))
    (M : (Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2))ˣ)
    (hU : (coordinateSpan (IndexSet n D)).map (linearOfUnit M).toLinearMap = U) :
    ∃ test : Word (OutsideLetter (IndexSet n D)) → Word (OutsideLetter (IndexSet n D)) → Bool,
      Primrec₂ test ∧ ∀ a b, test a b = true ↔
        transportedWord n D U M hU a = transportedWord n D U M hU b := by
  have he (w : Word (OutsideLetter (IndexSet n D))) :
      rootWordEmbed n D (value (outsideGenerator (IndexSet n D)) w) =
        (denote n (coordinateLabel n D) w).val := by
    rw [value_hom]
    exact congrArg (fun f => value f w) (funext (rootWordEmbed_letter n D))
  refine ⟨eqWord n (coordinateLabel n D), eqWord_rec n _, fun a b => ?_⟩
  rw [eqWord_spec, transportedWord, transportedWord, (spanTransport _ U M hU).injective.eq_iff]
  exact ⟨fun h => rootWordEmbed_inj n D ((he a).trans ((congrArg Subtype.val h).trans (he b).symm)),
    fun h => Subtype.ext ((he a).symm.trans ((congrArg (rootWordEmbed n D) h).trans (he b)))⟩

/-- The auxiliary reference exists with complementary rank exactly r − dim U. -/
theorem choose_span_reference
    (U : Submodule (ZMod 2) (Columns (I := Fin (n + 3)))) :
    ∃ D : List (Fin (n + 3)), ∃ M : (Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2))ˣ,
      (coordinateSpan (IndexSet n D)).map (linearOfUnit M).toLinearMap = U ∧
      Fintype.card ((IndexSet n D)ᶜ : Set (Fin (n + 3))) =
        n + 3 - Module.finrank (ZMod 2) U := by
  classical
  obtain ⟨D, M, hM⟩ := representable_span U
  let L := D.toFinset.toList
  have hD : IndexSet n L = D := by ext i; simp [IndexSet, L]
  refine ⟨L, M, hD.symm ▸ hM, ?_⟩
  let J := IndexSet n L
  have hRank := (linearOfUnit M).finrank_map_eq (coordinateSpan J)
  have hJ : (coordinateSpan J).map (linearOfUnit M).toLinearMap = U := by
    change (coordinateSpan (IndexSet n L)).map (linearOfUnit M).toLinearMap = U
    rw [hD]
    exact hM
  rw [hJ, coordinateSpan_finrank] at hRank
  have hCard := Fintype.card_congr (Equiv.Set.sumCompl J)
  rw [Fintype.card_sum, Fintype.card_fin] at hCard
  change Fintype.card (Jᶜ : Set (Fin (n + 3))) = _
  omega

theorem choose_allowed_span_reference
    (U : Submodule (ZMod 2) (Columns (I := Fin (n + 3))))
    (hd : Module.finrank (ZMod 2) U ≤ n) :
    ∃ D : List (Fin (n + 3)), ∃ M : (Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2))ˣ,
      (coordinateSpan (IndexSet n D)).map (linearOfUnit M).toLinearMap = U ∧
      3 ≤ Fintype.card ((IndexSet n D)ᶜ : Set (Fin (n + 3))) := by
  obtain ⟨D, M, hM, hCard⟩ := choose_span_reference n U
  exact ⟨D, M, hM, by rw [hCard]; omega⟩

/-- All properties of the manuscript's literal P_U, with its exact
dim U ≤ r−3 restriction, for every binary subspace U. -/
theorem arbitrary_span_structure
    (U : Submodule (ZMod 2) (Columns (I := Fin (n + 3))))
    (hd : Module.finrank (ZMod 2) U ≤ n) :
    ∃ D : List (Fin (n + 3)), ∃ M : (Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2))ˣ,
      ∃ hU : (coordinateSpan (IndexSet n D)).map (linearOfUnit M).toLinearMap = U,
        let k := Fintype.card (IndexSet n D)
        let d := Fintype.card ((IndexSet n D)ᶜ : Set (Fin (n + 3)))
        let κ := inverseNat (parabolicMajorant k d)
        Subgroup.closure (Set.range (spanTransport (IndexSet n D) U M hU ∘
          outsideGenerator (IndexSet n D))) = ⊤ ∧
        (∃ test : Word (OutsideLetter (IndexSet n D)) →
            Word (OutsideLetter (IndexSet n D)) → Bool,
          Primrec₂ test ∧ ∀ a b, test a b = true ↔
            transportedWord n D U M hU a = transportedWord n D U M hU b) ∧
        0 < κ ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (π : spanStabilizer (A := A) U →* K ≃ₗᵢ[ℂ] K) (ξ : K),
          ξ ∈ (fixed π ⊤)ᗮ →
          ∃ s : OutsideLetter (IndexSet n D),
            (κ : ℝ) * ‖ξ‖ ≤
              ‖π (spanTransport (IndexSet n D) U M hU
                (outsideGenerator (IndexSet n D) s)) ξ - ξ‖ := by
  obtain ⟨D, M, hU, hD⟩ := choose_allowed_span_reference n U hd
  refine ⟨D, M, hU, transported_alphabet_generates _ hD U M hU,
    transported_word_problem n D U M hU, inverseNat_pos _ (parabolicMajorant_pos _ _), ?_⟩
  intro K _ _ _ π ξ hξ
  exact transported_kazhdan _ hD U M hU π ξ hξ

end Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicWords
