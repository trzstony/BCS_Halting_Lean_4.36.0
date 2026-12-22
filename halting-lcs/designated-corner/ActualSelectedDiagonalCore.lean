import ActualSelectedFixedKind
import ActualSelectedParabolicGeneration
import ActualDiagonalGroup
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-! The exact acting group for the selected ergodicity argument is the
same diagonal subgroup as in the finite transfer. Freezing only the
root pair leaves an arbitrary varying coefficient section. -/
namespace HaltingLCS.ActualSelectedBlock
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors
open HaltingLCS.AuxiliaryGap.Parabolic
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendGerm
open HaltingLCSExtendWords.Base HaltingLCSExtendCornerGerm
open HaltingLCS.SteinbergExtension
open ParabolicFromExtension (color)
open CornerBasisTransfer CornerWordTransport

noncomputable section

variable {r : ℕ}

def firstFin (x : GermFirstBlock.First r) : Fin r :=
  match h : x.val with
  | .inl i => i
  | .inr i => False.elim (by
      have hx := x.property
      rcases i with i | i <;> simp [h,color,blockRank] at hx)

@[simp] theorem firstFin_index (x : GermFirstBlock.First r) : Sum.inl (firstFin x) = x.val := by
  rcases x with ⟨x,hx⟩
  rcases x with i | (i | i)
  · rfl
  · simp [color,blockRank] at hx
  · simp [color,blockRank] at hx

theorem firstFin_pair_ne (p : GermFirstBlock.FirstPairs r) :
    firstFin p.val.1 ≠ firstFin p.val.2 := by
  intro he
  apply p.property
  apply Subtype.ext
  simpa only [firstFin_index] using congrArg (Sum.inl : Fin r → Index r) he

section Diagonal

variable {S E G : Type} [Group G] [AddCommGroup E] [Module (ZMod 2) E] {hr : 4 < r}
variable (A : Input (manuscriptGeometry r hr) S E G)

theorem diagonalRoot_eq_ordered (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S) :
    (diagonalRoot r hr A i j hij a).val =
      ParabolicFromExtension.root A (.inl i) (.inl j) (Sum.inl_injective.ne hij) a := by
  rw [ParabolicFromExtension.root_eq_poly A _ (by rfl)]
  rfl

theorem actual_diagonal_eq_first_block :
    let _ := ParabolicFromExtension.orderedRoots A
    diagonalSubgroup r hr A = Parabolic.block (A := BinaryAlgebra S) (@color r) 0 0 := by
  let _ := ParabolicFromExtension.orderedRoots A
  unfold diagonalSubgroup Parabolic.block
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨i,j,hij,a,hg⟩
    refine ⟨.inl i,.inl j,Sum.inl_injective.ne hij,a,rfl,rfl,?_⟩
    exact hg.trans (diagonalRoot_eq_ordered A i j hij a)
  · rintro ⟨i,j,hij,a,hi,hj,hg⟩
    rcases i with i | (i | i)
    · rcases j with j | (j | j)
      · exact ⟨i,j,fun he => hij (congrArg Sum.inl he),a,hg⟩
      · simp [color,blockRank] at hj
      · simp [color,blockRank] at hj
    · simp [color,blockRank] at hi
    · simp [color,blockRank] at hi

end Diagonal

section Sections

variable {D E : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
variable [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)]
variable {r : ℕ} {hr : 4 < r} {S : Type}
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) D R.unit)
local notation "A" => R.extensionInput coords hunit
local notation "P" => diagonalSubgroup r hr A
local notation "qq" => TracialUnitaryQuotient.q (Ω : Filter ℕ) dim
local notation "PP" => GermFirstBlock.FirstPairs r

def diagonalSection (p : PP) (a : ∀ i, D i) : P :=
  diagonalRoot r hr A (firstFin p.val.1) (firstFin p.val.2) (firstFin_pair_ne p)
    (first (coords.symm (cls (Ω : Filter ℕ) D a)))

theorem diagonalSection_lookup (p : PP) (a : ∀ i, D i) :
    (P).subtype (diagonalSection Ω dim R coords hunit p a) =
      qq (fun n => R.T n p.val.1.val p.val.2.val (R.includeD n (a n))) := by
  change ((A).toBase.poly (allowed (topEmbedding r) (topEmbedding_block r hr)
    (firstFin_pair_ne p)) (first (coords.symm (cls (Ω : Filter ℕ) D a)))).toMul = _
  rw [R.extend_cls]
  simp only [topEmbedding, Function.Embedding.coeFn_mk, firstFin_index]

end Sections
end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.actual_diagonal_eq_first_block
#print axioms HaltingLCS.ActualSelectedBlock.diagonalSection_lookup
