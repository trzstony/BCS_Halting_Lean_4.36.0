import SteinbergExtension
import AbstractBinarySpanAngle
import ActualTableBoundary

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace HaltingLCS.ActualCornerErrors
open Papers.LowTotalDegree.BCSHalting HaltingLCS.SpectralRoots
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCSExtendTable HaltingLCS.SteinbergExtension
open HaltingLCS.LiteralTests AbstractBinarySpanAngle
open scoped commutatorElement

noncomputable section
variable {E S G : Type} [Group G] [AddCommGroup E] [Module (ZMod 2) E]
variable (r : ℕ) (hr : 4 < r)
variable (A : Input (manuscriptGeometry r hr) S E G)

def topEmbedding (r : ℕ) : Fin r ↪ Index r := ⟨Sum.inl, Sum.inl_injective⟩

theorem topEmbedding_block : ∀ i j, (manuscriptGeometry r hr).block (topEmbedding r i) =
    (manuscriptGeometry r hr).block (topEmbedding r j) := fun _ _ => rfl

def diagonalSet : Set G :=
  {g | ∃ (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S),
    g = imageLetter A (topEmbedding r) (topEmbedding_block r hr) ⟨i,j,hij,a⟩}

def diagonalSubgroup : Subgroup G := Subgroup.closure (diagonalSet r hr A)

def diagonalRoot (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S) : diagonalSubgroup r hr A :=
  ⟨imageLetter A (topEmbedding r) (topEmbedding_block r hr) ⟨i,j,hij,a⟩,
    Subgroup.subset_closure ⟨i,j,hij,a,rfl⟩⟩

theorem diagonal_generates :
    Subgroup.closure {g : diagonalSubgroup r hr A |
      ∃ (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S), g = diagonalRoot r hr A i j hij a} = ⊤ := by
  classical
  let P := diagonalSubgroup r hr A
  let K : Subgroup P := Subgroup.closure {g : P |
    ∃ (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S), g = diagonalRoot r hr A i j hij a}
  change K = ⊤
  apply top_unique
  intro x _
  have hx : x.val ∈ K.map P.subtype := by
    apply (Subgroup.closure_le _).mpr _ x.property
    intro a ha
    rcases ha with ⟨i,j,hij,b,rfl⟩
    exact ⟨diagonalRoot r hr A i j hij b,Subgroup.subset_closure ⟨i,j,hij,b,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := hx
  have hyx : y = x := Subtype.ext he
  change x ∈ (K : Set P)
  exact hyx ▸ hy

/-- Take the concrete root-generated image as the acting group. This
avoids requiring a splitting of an abstract central extension. -/
@[instance_reducible] def diagonalRootSystem : RootSystem (Fin r) (BinaryAlgebra S) (diagonalSubgroup r hr A) where
  root := diagonalRoot r hr A
  root_zero i j hij := Subtype.ext (congrArg Additive.toMul
    (map_zero (A.toBase.poly (allowed (topEmbedding r) (topEmbedding_block r hr) hij))))
  root_add i j hij a b := by
    apply Subtype.ext
    exact congrArg Additive.toMul (map_add (A.toBase.poly (allowed (topEmbedding r) (topEmbedding_block r hr) hij)) a b)
  root_commute i j k l hij hkl hjk hli a b := by
    apply Subtype.ext
    exact (A.toBase.poly_commute (allowed (topEmbedding r) (topEmbedding_block r hr) hij)
      (allowed (topEmbedding r) (topEmbedding_block r hr) hkl)
      ⟨(topEmbedding r).injective.ne hli.symm,(topEmbedding r).injective.ne hjk⟩ a b).eq
  root_chain i j k hij hjk hik a b := by
    apply Subtype.ext
    exact A.toBase.poly_product (allowed (topEmbedding r) (topEmbedding_block r hr) hij)
      (allowed (topEmbedding r) (topEmbedding_block r hr) hjk) ((topEmbedding r).injective.ne hik) a b
  generates := diagonal_generates r hr A

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.diagonalRootSystem
