import ParabolicTriangularGap
import ParabolicMiddleMovement
import SteinbergExtension

/-! The ordered roots of the manuscript's triangular group are exactly
the polynomial roots already constructed by the extension theorem. The
middle diagonal homomorphism is the actual homomorphism from the
presented Steinberg group supplied by that extension. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap.ParabolicFromExtension

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCS.SpectralRoots.SteinbergPresentation (Steinberg gen)
open scoped commutatorElement

noncomputable section

/-- The literal blocks of sizes r, 6 and 1, indexed by their order. -/
def color {r : ℕ} (i : Index r) : Fin 3 :=
  ⟨blockRank i, by rcases i with i | (i | i) <;> simp [blockRank]⟩

theorem color_val {r : ℕ} (i : Index r) : (color i).val = blockRank i := rfl

variable {r : ℕ} {hr : 4 < r}

theorem allowed {i j : Index r} (hij : i ≠ j) (h : color i ≤ color j) :
    (manuscriptGeometry r hr).Allowed i j := ⟨hij, h⟩

variable {S E G : Type} [Group G] [AddCommGroup E] [Module (ZMod 2) E]
variable (P : Input (manuscriptGeometry r hr) S E G)

/-- Only allowed polynomial entries are used; no full ambient root
system is imposed on the representation. -/
@[instance_reducible] def orderedRoots : Parabolic.OrderedRoots (Index r) (BinaryAlgebra S) G color where
  entry _ _ hij h a := (P.toBase.poly (allowed hij h) a).toMul
  zero _ _ hij h := P.toBase.poly_zero (allowed hij h)
  add _ _ hij h a b := P.toBase.poly_add (allowed hij h) a b
  commute _ _ _ _ hij hkl h₁ h₂ hjk hli a b :=
    P.toBase.poly_commute (allowed hij h₁) (allowed hkl h₂) ⟨hli.symm,hjk⟩ a b
  chain _ _ _ hij hjk hik h₁ h₂ a b :=
    P.toBase.poly_product (allowed hij h₁) (allowed hjk h₂) hik a b

/-- The triangular root notation for the actual extension input. -/
def root (i j : Index r) (hij : i ≠ j) (a : BinaryAlgebra S) : G :=
  letI := orderedRoots P
  Parabolic.root i j hij a

theorem root_eq_poly {i j : Index r} (hij : i ≠ j) (h : color i ≤ color j)
    (a : BinaryAlgebra S) :
    root P i j hij a = (P.toBase.poly (allowed hij h) a).toMul := by
  let _ := orderedRoots P
  exact Parabolic.root_allowed hij h a

theorem root_first {i j : Index r} (hij : i ≠ j) (h : color i ≤ color j)
    (a : Coordinates S) :
    root P i j hij (first a) = (P.X i j (P.includeD a)).toMul := by
  rw [root_eq_poly P hij h, P.agrees_first]

abbrev Middle (r : ℕ) := Parabolic.Row (@color r) 1

def middleEmbedding : Middle r ↪ Index r := ⟨Subtype.val, Subtype.val_injective⟩

theorem middle_same_block (i j : Middle r) :
    (manuscriptGeometry r hr).block (middleEmbedding i) =
      (manuscriptGeometry r hr).block (middleEmbedding j) :=
  congrArg Fin.val (i.property.trans j.property.symm)

/-- The precise Steinberg homomorphism used for the middle block. -/
def middleHom : Steinberg (Middle r) (BinaryAlgebra S) →* G :=
  SteinbergExtension.steinbergHom P middleEmbedding middle_same_block

@[simp] theorem middleHom_gen {i j : Middle r} (hij : i ≠ j) (a : BinaryAlgebra S) :
    middleHom P (gen i j hij a) = root P i.val j.val (Subtype.val_injective.ne hij) a := by
  have h : color i.val ≤ color j.val := (i.property.trans j.property.symm).le
  rw [middleHom, SteinbergExtension.steinbergHom_gen, root_eq_poly P _ h]
  rfl

theorem middle_range_eq_block :
    let _ := orderedRoots P
    (middleHom P).range = Parabolic.block (A := BinaryAlgebra S) (@color r) 1 1 := by
  let _ := orderedRoots P
  rw [ParabolicMiddleMovement.range_eq_root_closure]
  unfold Parabolic.block
  congr 1
  ext g
  constructor
  · rintro ⟨i,j,hij,a,hg⟩
    exact ⟨i.val,j.val,Subtype.val_injective.ne hij,a,i.property,j.property,
      hg.trans (middleHom_gen P hij a)⟩
  · rintro ⟨i,j,hij,a,hi,hj,hg⟩
    let i' : Middle r := ⟨i,hi⟩
    let j' : Middle r := ⟨j,hj⟩
    have hij' : i' ≠ j' := fun he => hij (congrArg Subtype.val he)
    exact ⟨i',j',hij',a,hg.trans (middleHom_gen P hij' a).symm⟩

def firstEquiv (r : ℕ) : Fin r ≃ Parabolic.Row (@color r) 0 :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i, rfl⟩) (by
    constructor
    · intro i j h
      exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      rcases i with i | (i | i)
      · exact ⟨i,rfl⟩
      · exact ((by decide : (1 : Fin 3) ≠ 0) hi).elim
      · exact ((by decide : (2 : Fin 3) ≠ 0) hi).elim)

def middleEquiv (r : ℕ) : Fin 6 ≃ Middle r :=
  Equiv.ofBijective (fun i => ⟨Sum.inr (Sum.inl i), rfl⟩) (by
    constructor
    · intro i j h
      exact Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h))
    · rintro ⟨i,hi⟩
      rcases i with i | (i | i)
      · exact ((by decide : (0 : Fin 3) ≠ 1) hi).elim
      · exact ⟨i,rfl⟩
      · exact ((by decide : (2 : Fin 3) ≠ 1) hi).elim)

def lastEquiv (r : ℕ) : Unit ≃ Parabolic.Row (@color r) 2 :=
  Equiv.ofBijective (fun i => ⟨Sum.inr (Sum.inr i), rfl⟩) (by
    constructor
    · intro i j _
      exact Subsingleton.elim i j
    · rintro ⟨i,hi⟩
      rcases i with i | (i | i)
      · exact ((by decide : (0 : Fin 3) ≠ 2) hi).elim
      · exact ((by decide : (1 : Fin 3) ≠ 2) hi).elim
      · exact ⟨i,rfl⟩)

@[simp] theorem first_card (r : ℕ) : Fintype.card (Parabolic.Row (@color r) 0) = r := by
  rw [Fintype.card_congr (firstEquiv r).symm, Fintype.card_fin]

@[simp] theorem middle_card (r : ℕ) : Fintype.card (Middle r) = 6 := by
  rw [Fintype.card_congr (middleEquiv r).symm, Fintype.card_fin]

@[simp] theorem last_card (r : ℕ) : Fintype.card (Parabolic.Row (@color r) 2) = 1 := by
  rw [Fintype.card_congr (lastEquiv r).symm, Fintype.card_unique]

end

end HaltingLCS.AuxiliaryGap.ParabolicFromExtension
