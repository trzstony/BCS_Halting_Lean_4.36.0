module

public import Papers.LowTotalDegree.BCSHalting.EJMachineDisplacement
public import Papers.LowTotalDegree.BCSHalting.PrecisionPOneGroup
import Mathlib.Tactic

/-! The precision compiler's P₁ is the actual one-row parabolic: its first
column is fixed, the complementary diagonal is elementary, and the remaining
row is unrestricted. Displacement uses its published block coefficient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJPOneDisplacement

open MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups MatrixMachineKazhdan
open MatrixBlockDecomposition MatrixBlockFactorEntries MatrixBlockSubgroups
open MatrixBlockDisplacement MatrixBlockKazhdanConstants MatrixBlockTransport
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch GroupDisplacement
open PrecisionPOneGroup PrecisionPOneWords
open EJDiagonalAssembly EJKazhdanScalars EJDiagonalKazhdan FiniteMatrixSpecialization
open scoped BigOperators

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def splitOne (n : ℕ) : (Unit ⊕ Fin (n + 3)) ≃ Fin ((n + 1) + 3) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) .inr
  left_inv := by rintro (⟨⟩ | j) <;> rfl
  right_inv := by intro i; induction i using Fin.cases <;> rfl

@[simp] theorem splitOne_left (n : ℕ) (i : Unit) :
    splitOne n (.inl i) = 0 := rfl

@[simp] theorem splitOne_right (n : ℕ) (j : Fin (n + 3)) :
    splitOne n (.inr j) = j.succ := rfl

abbrev SplitUnits (n : ℕ) := (Matrix (Unit ⊕ Fin (n + 3)) (Unit ⊕ Fin (n + 3)) A)ˣ

def pOneSplit (n : ℕ) : Subgroup (SplitUnits n) :=
  parabolicSubgroup Unit (elementary (Fin (n + 3)) A)

def pOneUnits (n : ℕ) : SplitUnits n →* G (n + 1) :=
  (topEmbed (n + 1)).comp (unitsReindex (splitOne n))

theorem pOneUnits_root (n : ℕ) (i j : Unit ⊕ Fin (n + 3)) (hij : i ≠ j) (a : A) :
    pOneUnits n (transvectionUnit i j hij a) =
      transvectionUnit (top (n + 1) (splitOne n i)) (top (n + 1) (splitOne n j))
        (((splitOne n).toEmbedding.trans (top (n + 1))).injective.ne hij) a := by
  rw [pOneUnits, MonoidHom.comp_apply, unitsReindex_transvection, topEmbed_single]

theorem pOne_root_mem (n : ℕ) (i : Unit ⊕ Fin (n + 3)) (j : Fin (n + 3))
    (hij : i ≠ Sum.inr j) (a : A) :
    transvectionUnit i (.inr j) hij a ∈ pOneSplit n := by
  cases i with
  | inl i =>
    rw [← upperRight_single i j a]
    refine ⟨1, (elementary (Fin (n + 3)) A).one_mem, Matrix.single i j a, ?_⟩
    simp [parabolic]
  | inr i =>
    have h : i ≠ j := fun e => hij (congrArg Sum.inr e)
    rw [← rightDiag_transvection Unit h a]
    refine ⟨transvectionUnit i j h a, elementary_mem h a, 0, ?_⟩
    simp [parabolic, upperRight_zero]

theorem target_root_mem (n : ℕ) (i : Unit ⊕ Fin (n + 3)) (j : Fin (n + 3))
    (hij : i ≠ Sum.inr j) (a : A) :
    pOneUnits n (transvectionUnit i (.inr j) hij a) ∈ group (n + 1) (pOneLabel (n + 1)) := by
  rw [pOne_group, pOneUnits_root]
  exact Subgroup.subset_closure ⟨splitOne n i, (splitOne n) (.inr j),
    (splitOne n).injective.ne hij, Fin.succ_ne_zero _, a, rfl⟩

theorem pOneUnits_mapsTo (n : ℕ) :
    pOneSplit n ≤ (group (n + 1) (pOneLabel (n + 1))).comap (pOneUnits n) := by
  let S := group (n + 1) (pOneLabel (n + 1))
  have hD : elementary (Fin (n + 3)) A ≤ S.comap ((pOneUnits n).comp (rightDiag Unit)) := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, j, hij, a, rfl⟩
    change pOneUnits n (rightDiag Unit (transvectionUnit i j hij a)) ∈ S
    rw [rightDiag_transvection]
    exact target_root_mem n (.inr i) j (Sum.inr_injective.ne hij) a
  have hB (B : Matrix Unit (Fin (n + 3)) A) : pOneUnits n (upperRight B) ∈ S := by
    let S₀ : AddSubgroup (Matrix Unit (Fin (n + 3)) A) := {
      carrier := {B | pOneUnits n (upperRight B) ∈ S}
      zero_mem' := by simp [upperRight_zero]
      add_mem' := by
        intro B C hB hC
        change pOneUnits n (upperRight (B + C)) ∈ S
        rw [upperRight_add, map_mul]
        exact S.mul_mem hB hC
      neg_mem' := by
        intro B hB
        change pOneUnits n (upperRight (-B)) ∈ S
        have hInv : upperRight (-B) = (upperRight B)⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← upperRight_add, add_neg_cancel, upperRight_zero]
        rw [hInv, map_inv]
        exact S.inv_mem hB }
    change B ∈ S₀
    rw [Matrix.matrix_eq_sum_single B]
    apply S₀.sum_mem
    intro i _
    apply S₀.sum_mem
    intro j _
    change pOneUnits n (upperRight (Matrix.single i j (B i j))) ∈ S
    rw [upperRight_single]
    exact target_root_mem n (.inl i) j (by simp) _
  rintro g ⟨D, hD', B, rfl⟩
  change pOneUnits n (parabolic D B) ∈ S
  rw [parabolic, map_mul]
  exact S.mul_mem (hD hD') (hB B)

def pOneFromSplit (n : ℕ) : pOneSplit n →* group (n + 1) (pOneLabel (n + 1)) :=
  ((pOneUnits n).comp (pOneSplit n).subtype).codRestrict _
    (fun g => pOneUnits_mapsTo n g.property)

theorem pOneFromSplit_surjective (n : ℕ) : Function.Surjective (pOneFromSplit n) := by
  have h : group (n + 1) (pOneLabel (n + 1)) ≤ (pOneSplit n).map (pOneUnits n) := by
    rw [pOne_group]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, j, hij, hj, a, rfl⟩
    let i' := (splitOne n).symm i
    let j' := j.pred hj
    have hi' : splitOne n i' = i := (splitOne n).apply_symm_apply _
    have hj' : splitOne n (.inr j') = j := Fin.succ_pred j hj
    have hne : i' ≠ Sum.inr j' := fun he => hij (hi'.symm.trans
      ((congrArg (splitOne n) he).trans hj'))
    refine ⟨transvectionUnit i' (.inr j') hne a, pOne_root_mem n i' j' hne a, ?_⟩
    rw [pOneUnits_root]
    congr
  intro g
  obtain ⟨a, ha, he⟩ := h g.property
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

def pOneDiag (n : ℕ) : elementary (Fin (n + 3)) A →* pOneSplit n :=
  ((rightDiag Unit).comp (elementary (Fin (n + 3)) A).subtype).codRestrict _ (fun g => by
    refine ⟨g.val, g.property, 0, ?_⟩
    change rightDiag Unit _ = parabolic _ 0
    simp [parabolic, upperRight_zero])

def splitLetter (n : ℕ) (i : Unit ⊕ Fin (n + 3)) (j : Fin (n + 3))
    (hij : i ≠ Sum.inr j) (a : Coefficient) : POneLetter (n + 1) :=
  localLetter (n + 1) ((splitOne n).injective.ne hij) (Fin.succ_ne_zero j) a

theorem split_word (n : ℕ) (i : Unit ⊕ Fin (n + 3)) (j : Fin (n + 3))
    (hij : i ≠ Sum.inr j) (c : Coefficient) :
    pOneFromSplit n
        ⟨transvectionUnit i (.inr j) hij (coeff (FreeAlgebra.ι (ZMod 2)) c),
          pOne_root_mem n i j hij _⟩ =
      denote (n + 1) (pOneLabel (n + 1)) [(splitLetter n i j hij c, false)] := by
  apply Subtype.ext
  change pOneUnits n (transvectionUnit i (.inr j) hij _) =
    pValue (n + 1) (splitLetter n i j hij c).val * 1
  rw [pOneUnits_root, mul_one]
  rfl

theorem pOne_uniform (n : ℕ) (π : group (n + 1) (pOneLabel (n + 1)) →* K ≃ₗᵢ[ℂ] K)
    (v : K) (δ : ℝ) (hGen : ∀ s : POneLetter (n + 1),
      ‖π (denote (n + 1) (pOneLabel (n + 1)) [(s, false)]) v - v‖ ≤ δ)
    (g : group (n + 1) (pOneLabel (n + 1))) :
    ‖π g v - v‖ ≤
      (2 / diagonalConstant (n + 3) + ↑(n + 3) * elementaryConstant (diagonalConstant (n + 3))) *
        δ := by
  obtain ⟨g, rfl⟩ := pOneFromSplit_surjective n g
  let U := π.comp (pOneFromSplit n)
  have hD (L : (Matrix (Fin (n + 3)) (Fin (n + 3)) A)ˣ) (hL : L ∈ elementary (Fin (n + 3)) A) :
      Bound U v (rightDiag Unit L) ((2 / diagonalConstant (n + 3)) * δ) := by
    refine ⟨(pOneDiag n ⟨L, hL⟩).property, ?_⟩
    have hh := all_elements_complex (I := Fin (n + 3)) (by simp) (U.comp (pOneDiag n)) v δ
      (fun s => by
        let i := (Sum.inr s.1.val.1 : Unit ⊕ Fin (n + 3))
        let j := s.1.val.2
        let hij : i ≠ Sum.inr j := Sum.inr_injective.ne s.1.property
        have he : pOneDiag n (sigma s) =
            ⟨transvectionUnit i (.inr j) hij (coeff (FreeAlgebra.ι (ZMod 2)) s.2),
              pOne_root_mem n i j hij _⟩ := by
          apply Subtype.ext
          change rightDiag Unit (transvectionUnit _ _ s.1.property _) = _
          rw [rightDiag_transvection]
        change ‖π (pOneFromSplit n (pOneDiag n (sigma s))) v - v‖ ≤ δ
        rw [he, split_word]
        exact hGen _) ⟨L, hL⟩
    rw [Fintype.card_fin] at hh
    exact hh
  have hB (i : Unit) (j : Fin (n + 3)) :
      Bound U v (upperRight (Matrix.single i j (1 : A))) δ := by
    have hi : (Sum.inl i : Unit ⊕ Fin (n + 3)) ≠ Sum.inr j := by simp
    have he := pOne_root_mem n (.inl i) j hi 1
    rw [← upperRight_single] at he
    refine ⟨he, ?_⟩
    have hEq : (⟨upperRight (Matrix.single i j (1 : A)), he⟩ : pOneSplit n) =
        ⟨transvectionUnit (.inl i) (.inr j) hi (coeff (FreeAlgebra.ι (ZMod 2)) 0),
          pOne_root_mem n (.inl i) j hi _⟩ :=
      Subtype.ext (upperRight_single i j 1)
    change ‖π (pOneFromSplit n ⟨_, he⟩) v - v‖ ≤ δ
    rw [hEq, split_word]
    exact hGen _
  have h := parabolicSubgroup_bounded U v (diagonalConstant (n + 3)) δ (by simp) hD hB g
  rw [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, one_mul] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.EJPOneDisplacement
