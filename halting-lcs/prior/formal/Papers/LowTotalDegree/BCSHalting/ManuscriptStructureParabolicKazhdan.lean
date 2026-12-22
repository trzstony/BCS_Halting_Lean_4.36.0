module

public import Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicGeometry
public import Papers.LowTotalDegree.BCSHalting.ManuscriptStructurePropertyT
import Mathlib.Tactic

/-! The exact manuscript block displacement and a computable positive
Kazhdan lower bound for every transported P_U of codimension at least three. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicKazhdan

open Matrix CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryDiagonalBlock
open MatrixMachineWitness MatrixMachineKazhdan MatrixBlockDecomposition MatrixBlockSubgroups
open MatrixBlockDisplacement MatrixBlockKazhdanConstants MatrixBlockTransport
open EJDiagonalKazhdan EJKazhdanScalars EJDiagonalAssembly EJPrecisionBounds
open BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanTransport BinarySpanAngle
open HilbertSubgroupProjection ManuscriptStructurePropertyT ManuscriptStructureParabolicGeometry

variable {I K : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The manuscript's exact displacement factor for k fixed columns and d
complementary columns. -/
def parabolicCoefficient (k d : ℕ) : ℝ :=
  2 / diagonalConstant d + k * d * elementaryConstant (diagonalConstant d)

/-- The integer majorant supplies a positive rational Kazhdan lower bound. -/
def parabolicMajorant (k d : ℕ) : ℕ :=
  diagonalMajorant d + k * d * elementaryMajorant d

theorem parabolicMajorant_pos (k d : ℕ) : 0 < parabolicMajorant k d := by
  unfold parabolicMajorant diagonalMajorant
  omega

theorem parabolicCoefficient_le (k d : ℕ) (hd : 1 ≤ d) :
    parabolicCoefficient k d ≤ (parabolicMajorant k d : ℝ) := by
  unfold parabolicCoefficient parabolicMajorant
  push_cast
  exact add_le_add (diagonal_le_majorant d hd)
    (mul_le_mul_of_nonneg_left (elementary_le_majorant d hd) (by positivity))

variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

local notation "J" => (Dᶜ : Set I)
local notation "P₀" => outside (A := A) D

omit [DecidablePred (· ∈ D)] in
theorem outside_uniform (hd : 3 ≤ Fintype.card J) (π : P₀ →* K ≃ₗᵢ[ℂ] K) (ξ : K) (δ : ℝ)
    (hGen : ∀ s : OutsideLetter D, ‖π (outsideGenerator D s) ξ - ξ‖ ≤ δ)
    (g : P₀) :
    ‖π g ξ - ξ‖ ≤ parabolicCoefficient (Fintype.card D) (Fintype.card J) * δ := by
  classical
  let _ : Encodable D := Encodable.ofEquiv _ (Fintype.equivFin D)
  let _ : Encodable J := Encodable.ofEquiv _ (Fintype.equivFin J)
  let d := Fintype.card J
  let W := π.comp (splitToOutside D)
  have hD (L : (Matrix J J A)ˣ) (hL : L ∈ elementary J A) :
      Bound W ξ (rightDiag D L) ((2 / diagonalConstant d) * δ) := by
    have hL' : rightDiag D L ∈ Split D := by
      refine ⟨L, hL, 0, ?_⟩
      rw [parabolic, upperRight_zero, mul_one]
    refine ⟨hL', ?_⟩
    have hEq : splitToOutside D ⟨rightDiag D L, hL'⟩ = diagonalIn D ⟨L, hL⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      rw [splitToOutside_val]
      rfl
    have hDGen (s : SigmaIndex J) : ‖(π.comp (diagonalIn D)) (sigma s) ξ - ξ‖ ≤ δ := by
      rcases s with ⟨⟨⟨i, j⟩, hij⟩, a⟩
      have hs : diagonalIn D (sigma (⟨(i, j), hij⟩, a)) =
          outsideGenerator D ⟨(⟨(i.val, j.val), fun e => hij (Subtype.ext e)⟩, a), j.property⟩ :=
        Subtype.ext (diagonalIn_root D i j hij _)
      rw [MonoidHom.comp_apply, hs]
      exact hGen _
    change ‖π (splitToOutside D ⟨rightDiag D L, hL'⟩) ξ - ξ‖ ≤ _
    rw [hEq]
    exact all_elements_complex hd (π.comp (diagonalIn D)) ξ δ hDGen ⟨L, hL⟩
  have hU (i : D) (j : J) : Bound W ξ (upperRight (Matrix.single i j (1 : A))) δ := by
    have hS : upperRight (Matrix.single i j (1 : A)) ∈ Split D := by
      rw [upperRight_single]
      exact split_root_mem D (.inl i) j (by simp) 1
    refine ⟨hS, ?_⟩
    have hne : i.val ≠ j.val := fun e => j.property (e ▸ i.property)
    let s : OutsideLetter D := ⟨(⟨(i.val, j.val), hne⟩, 0), j.property⟩
    have hs : splitToOutside D ⟨upperRight (Matrix.single i j 1), hS⟩ =
        outsideGenerator D s := by
      apply Subtype.ext
      apply Subtype.ext
      rw [splitToOutside_val]
      change unitsReindex (Equiv.Set.sumCompl D) (upperRight (Matrix.single i j 1)) = _
      rw [upperRight_single, unitsReindex_transvection]
      rfl
    change ‖π (splitToOutside D ⟨upperRight (Matrix.single i j 1), hS⟩) ξ - ξ‖ ≤ δ
    rw [hs]
    exact hGen s
  obtain ⟨x, rfl⟩ := splitToOutside_surjective D g
  exact parabolicSubgroup_bounded W ξ (diagonalConstant d) δ (by omega) hD hU x

/-- The subgroup is exactly the chosen transported P_U; no
choice-independence premise is imposed beyond the actual binary transport. -/
def spanTransport (V : Submodule (ZMod 2) (Columns (I := I)))
    (M : (Matrix I I (ZMod 2))ˣ)
    (hV : (coordinateSpan D).map (linearOfUnit M).toLinearMap = V) :
    P₀ ≃* spanStabilizer (A := A) V :=
  ((MulAut.conj (binaryGL (A := A) M)).subgroupMap P₀).trans
    (MulEquiv.subgroupCongr (spanStabilizer_eq_of_transport V D M hV).symm)

omit [DecidablePred (· ∈ D)] [Fintype D] in
theorem transported_alphabet_generates (hd : 3 ≤ Fintype.card J)
    (V : Submodule (ZMod 2) (Columns (I := I))) (M : (Matrix I I (ZMod 2))ˣ)
    (hV : (coordinateSpan D).map (linearOfUnit M).toLinearMap = V) :
    Subgroup.closure (Set.range (spanTransport D V M hV ∘ outsideGenerator D)) = ⊤ := by
  let e := (spanTransport D V M hV).toMonoidHom
  have he : Set.range (spanTransport D V M hV ∘ outsideGenerator D) =
      e '' Set.range (outsideGenerator D) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  rw [he, ← MonoidHom.map_closure, outside_alphabet_generates D hd]
  exact Subgroup.map_top_of_surjective _ (spanTransport D V M hV).surjective

omit [DecidablePred (· ∈ D)] in
/-- The literal arbitrary-span Kazhdan bound with the same transported
alphabet, at every allowed complementary rank. -/
theorem transported_kazhdan (hd : 3 ≤ Fintype.card J)
    (V : Submodule (ZMod 2) (Columns (I := I))) (M : (Matrix I I (ZMod 2))ˣ)
    (hV : (coordinateSpan D).map (linearOfUnit M).toLinearMap = V)
    (π : spanStabilizer (A := A) V →* K ≃ₗᵢ[ℂ] K) (ξ : K)
    (hξ : ξ ∈ (fixed π ⊤)ᗮ) :
    ∃ s : OutsideLetter D,
      (inverseNat (parabolicMajorant (Fintype.card D) (Fintype.card J)) : ℝ) * ‖ξ‖ ≤
        ‖π (spanTransport D V M hV (outsideGenerator D s)) ξ - ξ‖ := by
  have hNon : Nonempty (OutsideLetter D) := by
    let _ : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne J
    exact ⟨⟨(⟨(i.val, j.val), fun e => hij (Subtype.ext e)⟩, 0), j.property⟩⟩
  rw [inverseNat, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  apply kazhdan_of_uniform (spanTransport D V M hV ∘ outsideGenerator D) _
    (by exact_mod_cast parabolicMajorant_pos (Fintype.card D) (Fintype.card J)) π ξ _ hξ
  intro δ hδ hGen g
  obtain ⟨a, rfl⟩ := (spanTransport D V M hV).surjective g
  exact (outside_uniform D hd (π.comp (spanTransport D V M hV).toMonoidHom) ξ δ hGen a).trans
    (mul_le_mul_of_nonneg_right (parabolicCoefficient_le _ _ (by omega)) hδ)

end Papers.LowTotalDegree.BCSHalting.ManuscriptStructureParabolicKazhdan
