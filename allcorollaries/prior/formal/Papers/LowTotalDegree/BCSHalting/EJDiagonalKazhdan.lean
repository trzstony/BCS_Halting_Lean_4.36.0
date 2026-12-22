module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRectangle
public import Papers.LowTotalDegree.BCSHalting.EJComplexDiagonal
public import Papers.LowTotalDegree.BCSHalting.ElementaryAngleKazhdanBridge
import Mathlib.Tactic

/-! Ershov–Jaikin-Zapirain (6.2) for the manuscript's diagonal
`EL_d(F₂⟨x,y,z⟩)`, with the exact published finite generating set and
constant. For a root block from color b to c, the split uses c alone
as the target block. Its complement has at least two rows, since both
other colors occur. Only the vertical form of the relative estimate
is therefore needed, with the original coefficient in dimension d. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJDiagonalKazhdan

open EJKassabovRelativeBridge EJKassabovTwoSlots EJKassabovRectangle
open EJKassabovRectangularAction EJKazhdanScalars EJDiagonalAssembly EJElementaryBlocks
open EJVertexMovement EJComplexDiagonal CorrectedCodeMatrixAction HilbertSubgroupProjection
open MatrixMachineWitness FourRelatorCompiler

def letterEquiv : Fin 3 ≃ Generator where
  toFun i := ![.x, .y, .z] i
  invFun
    | .x => 0
    | .y => 1
    | .z => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; cases i <;> rfl

local instance : Fintype Generator := Fintype.ofEquiv _ letterEquiv
local instance : Nonempty Generator := ⟨.x⟩

private theorem alphabet_card : Fintype.card Generator = 3 :=
  (Fintype.card_congr letterEquiv.symm).trans (Fintype.card_fin 3)

variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem tests_of_sigma (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hGen : ∀ s : SigmaIndex I, move U v (sigma s) ≤ δ) :
    Tests U v δ := by
  intro i j hij
  constructor
  · exact hGen (⟨(i, j), hij⟩, 0)
  · intro ℓ
    simpa only [move, sigma, coeff_var] using hGen (⟨(i, j), hij⟩, variableIndex ℓ)

def targetIndices (color : I → Fin 3) (c : Fin 3) :
    (Fin (Fintype.card (Rest color c)) ⊕ Fin (Fintype.card (Part color c))) ≃ I :=
  ((Fintype.equivFin (Rest color c)).symm.sumCongr (Fintype.equivFin (Part color c)).symm).trans
    ((Equiv.sumComm _ _).trans (splitColor color c))

omit [DecidableEq I] in
theorem targetIndices_left (color : I → Fin 3) (c : Fin 3) (i : Rest color c) :
    targetIndices color c (Sum.inl ((Fintype.equivFin (Rest color c)) i)) = i.val := by
  simp [targetIndices, splitColor, Equiv.Set.sumCompl]

omit [DecidableEq I] in
theorem targetIndices_right (color : I → Fin 3) (c : Fin 3) (j : Part color c) :
    targetIndices color c (Sum.inr ((Fintype.equivFin (Part color c)) j)) = j.val := by
  simp [targetIndices, splitColor, Equiv.Set.sumCompl]

def targetRectangle (color : I → Fin 3) (c : Fin 3) :
    Multiplicative (Matrix (Fin (Fintype.card (Rest color c)))
      (Fin (Fintype.card (Part color c))) A) →* elementary I A :=
  (reindexElem (targetIndices color c)).comp upperMap

theorem block_le_target_rectangle (color : I → Fin 3) {b c : Fin 3} (hbc : b ≠ c) :
    block (A := A) color b c ≤ (targetRectangle color c).range := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, j, hij, a, hi, hj, rfl⟩
  let ri : Rest color c := ⟨i, fun he => hbc (hi.symm.trans he)⟩
  let cj : Part color c := ⟨j, hj⟩
  let i' := (Fintype.equivFin (Rest color c)) ri
  let j' := (Fintype.equivFin (Part color c)) cj
  refine ⟨Multiplicative.ofAdd (Matrix.single i' j' a), ?_⟩
  change reindexElem (targetIndices color c) (upper (Matrix.single i' j' a)) = _
  rw [upper_single, reindexElem_root]
  have hi' : targetIndices color c (Sum.inl i') = i := targetIndices_left color c ri
  have hj' : targetIndices color c (Sum.inr j') = j := targetIndices_right color c cj
  congr

omit [DecidableEq I] in
theorem two_other_rows (color : I → Fin 3) (hColor : Function.Surjective color) (c : Fin 3) :
    2 ≤ Fintype.card (Rest color c) := by
  apply Fintype.one_lt_card_iff.mpr
  have h (c : Fin 3) : ∃ b e : Fin 3, b ≠ c ∧ e ≠ c ∧ b ≠ e := by
    fin_cases c
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨b, e, hb, he, hbe⟩ := h c
  obtain ⟨i, hi⟩ := hColor b
  obtain ⟨j, hj⟩ := hColor e
  refine ⟨⟨i, hi.trans_ne hb⟩, ⟨j, hj.trans_ne he⟩, ?_⟩
  intro heq
  have h' := congrArg (fun z : Rest color c => color z.val) heq
  exact hbe (hi.symm.trans (h'.trans hj))

omit [DecidableEq I] in
theorem one_target_column (color : I → Fin 3) (hColor : Function.Surjective color) (c : Fin 3) :
    0 < Fintype.card (Part color c) := by
  obtain ⟨j, hj⟩ := hColor c
  exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩

theorem relative_movement (color : I → Fin 3) (hColor : Function.Surjective color)
    (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (v : H) :
    RelativeMovement color U v := by
  intro δ hGen b c hbc g hg
  let p := Fintype.card (Rest color c)
  let q := Fintype.card (Part color c)
  let e := targetIndices color c
  let T := U.comp (reindexElem e)
  have hp : 2 ≤ p := two_other_rows color hColor c
  have hq : 0 < q := one_target_column color hColor c
  have hTests : Tests T v δ := by
    have h := tests_of_sigma U v δ hGen
    intro i j hij
    constructor
    · simpa only [T, MonoidHom.comp_apply, reindexElem_root] using (h (e i) (e j)
        (e.injective.ne hij)).1
    · intro ℓ
      simpa only [T, MonoidHom.comp_apply, reindexElem_root] using (h (e i) (e j)
        (e.injective.ne hij)).2 ℓ
  have hδ : 0 ≤ δ :=
    (norm_nonneg _).trans (hTests (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, hq⟩) (by simp)).1
  have hx := block_le_target_rectangle color hbc hg
  obtain ⟨B, rfl⟩ := hx
  have hcard : p + q = Fintype.card I := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  rw [← hcard]
  exact rectangle_of_two_rows alphabet_card hp hq T v δ hδ hTests B.toAdd

/-- The exact EJ constant for the manuscript generating set. -/
theorem diagonal_real (hd : 3 ≤ Fintype.card I) (U : elementary I A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (hv : v ∈ (fixed U ⊤)ᗮ) :
    ∃ s : SigmaIndex I, diagonalConstant (Fintype.card I) * ‖v‖ ≤ move U v (sigma s) :=
  exact_diagonal_movement_of_relative hd U v hv
    (relative_movement _ (threeColor_surjective hd) U v)

section Complement

open ElementaryAngleKazhdanBridge ElementaryDiagonalBlock ElementaryCoordinateAngle

variable {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

theorem complementary_kazhdan (hd : 3 ≤ Fintype.card (Dᶜ : Set I))
    (U : elementary I A →* H₀ ≃ₗᵢ[ℝ] H₀) :
    ComplementaryKazhdan D U (1 / 1000) := by
  intro v hv
  obtain ⟨s, hs⟩ := diagonal_real hd (U.comp (elementaryInclusion D)) v hv
  refine ⟨s.1.val.1, s.1.val.2, s.1.property, coeff (FreeAlgebra.ι (ZMod 2)) s.2, ?_⟩
  exact (mul_le_mul_of_nonneg_right (diagonalConstant_rank_bound _ hd) (norm_nonneg _)).trans hs

omit [DecidablePred (· ∈ D)] [Fintype D] in
theorem complementary_movement (hd : 3 ≤ Fintype.card (Dᶜ : Set I))
    (U : elementary I A →* H₀ ≃ₗᵢ[ℝ] H₀) :
    KazhdanMovement U D (1 / 1000) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  exact local_Kazhdan_supplies_movement D U (complementary_kazhdan D hd U)

end Complement

section Complex

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem diagonal_complex (hd : 3 ≤ Fintype.card I) (U : elementary I A →* K ≃ₗᵢ[ℂ] K)
    (v : K) (hv : v ∈ (fixed U ⊤)ᗮ) :
    ∃ s : SigmaIndex I,
      diagonalConstant (Fintype.card I) * ‖v‖ ≤ ‖U (sigma s) v - v‖ := by
  apply diagonal_complex_of_relative hd U v hv
  let _ := InnerProductSpace.rclikeToReal ℂ K
  exact relative_movement _ (threeColor_surjective hd) (realAction U) v

theorem fixed_distance_complex (hd : 3 ≤ Fintype.card I)
    (U : elementary I A →* K ≃ₗᵢ[ℂ] K) (v : K) (δ : ℝ)
    (hgen : ∀ s : SigmaIndex I, ‖U (sigma s) v - v‖ ≤ δ) :
    ‖(fixed U ⊤)ᗮ.starProjection v‖ ≤ δ / diagonalConstant (Fintype.card I) := by
  let V := fixed U ⊤
  let w := Vᗮ.starProjection v
  have hw : w ∈ Vᗮ := Vᗮ.starProjection_apply_mem v
  obtain ⟨s, hs⟩ := diagonal_complex hd U w hw
  have hfix : U (sigma s) (V.starProjection v) = V.starProjection v :=
    (V.starProjection_apply_mem v) _ (Subgroup.mem_top _)
  have he : U (sigma s) w - w = U (sigma s) v - v := by
    change U (sigma s) (Vᗮ.starProjection v) - Vᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val, map_sub, hfix, sub_sub_sub_cancel_right]
  rw [he] at hs
  apply (le_div_iff₀ (diagonalConstant_pos _)).2
  rw [mul_comm]
  exact hs.trans (hgen s)

theorem all_elements_complex (hd : 3 ≤ Fintype.card I)
    (U : elementary I A →* K ≃ₗᵢ[ℂ] K) (v : K) (δ : ℝ)
    (hgen : ∀ s : SigmaIndex I, ‖U (sigma s) v - v‖ ≤ δ) (g : elementary I A) :
    ‖U g v - v‖ ≤ (2 / diagonalConstant (Fintype.card I)) * δ := by
  apply all_elements_complex_of_relative hd U v δ _ hgen g
  let _ := InnerProductSpace.rclikeToReal ℂ K
  exact relative_movement _ (threeColor_surjective hd) (realAction U)

end Complex

end Papers.LowTotalDegree.BCSHalting.EJDiagonalKazhdan
