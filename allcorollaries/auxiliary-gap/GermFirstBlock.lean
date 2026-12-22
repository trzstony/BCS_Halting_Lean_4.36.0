import GermRootCoordinates
import SteinbergExtension

/-! The literal first diagonal subgroup P, its exact normalizer action,
and its actual uniform finite-coordinate root families. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.AuxiliaryGap.GermFirstBlock

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (Index manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates Input basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendTraceGerm.ApproxRoots (coeff coeff_unit coeff_generates)
open HaltingLCSExtendWords.Base (BinaryAlgebra)
open ALTTracialTransition (QuotUnits)
open HaltingLCS.SpectralRoots.SteinbergPresentation (Steinberg gen)
open ParabolicFromExtension (color)

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance binaryChar (S : Type) : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

variable {r : ℕ} {hr : 4 < r}

abbrev First (r : ℕ) := Parabolic.Row (@color r) 0
def firstEmbedding : First r ↪ Index r := ⟨Subtype.val, Subtype.val_injective⟩

theorem first_same_block (i j : First r) :
    (manuscriptGeometry r hr).block (firstEmbedding i) =
      (manuscriptGeometry r hr).block (firstEmbedding j) :=
  congrArg Fin.val (i.property.trans j.property.symm)

variable {S E G : Type} [Group G] [AddCommGroup E] [Module (ZMod 2) E]
variable (P : Input (manuscriptGeometry r hr) S E G)

def firstHom : Steinberg (First r) (BinaryAlgebra S) →* G :=
  SteinbergExtension.steinbergHom P firstEmbedding first_same_block

theorem firstHom_gen {i j : First r} (hij : i ≠ j) (a : BinaryAlgebra S) :
    firstHom P (gen i j hij a) = ParabolicFromExtension.root P i.val j.val (Subtype.val_injective.ne hij) a := by
  have h : color i.val ≤ color j.val := (i.property.trans j.property.symm).le
  rw [firstHom, SteinbergExtension.steinbergHom_gen, ParabolicFromExtension.root_eq_poly P _ h]
  rfl

theorem first_range :
    let _ := ParabolicFromExtension.orderedRoots P
    (firstHom P).range = Parabolic.block (A := BinaryAlgebra S) (@color r) 0 0 := by
  let _ := ParabolicFromExtension.orderedRoots P
  rw [ParabolicMiddleMovement.range_eq_root_closure]
  unfold Parabolic.block
  congr 1
  ext g
  constructor
  · rintro ⟨i,j,hij,a,hg⟩
    exact ⟨i.val,j.val,Subtype.val_injective.ne hij,a,i.property,j.property,hg.trans (firstHom_gen P hij a)⟩
  · rintro ⟨i,j,hij,a,hi,hj,hg⟩
    let i' : First r := ⟨i,hi⟩
    let j' : First r := ⟨j,hj⟩
    have hij' : i' ≠ j' := fun he => hij (congrArg Subtype.val he)
    exact ⟨i',j',hij',a,hg.trans (firstHom_gen P hij' a).symm⟩

theorem first_normalizes_H :
    let _ := ParabolicFromExtension.orderedRoots P
    (firstHom P).range ≤ Subgroup.normalizer
      (Parabolic.triangular (A := BinaryAlgebra S) (@color r) : Set G) := by
  let _ := ParabolicFromExtension.orderedRoots P
  rw [first_range P]
  unfold Parabolic.triangular
  apply le_trans _ (Subgroup.inf_normalizer_le_normalizer_sup _ _)
  apply le_inf
  · exact Parabolic.block_normalizes_of_separated (@color r) (by decide : (0 : Fin 3) ≠ 1) (by decide)
  · apply le_trans _ (Subgroup.inf_normalizer_le_normalizer_sup _ _)
    exact le_inf
      (Parabolic.diagonal_normalizes_block (@color r) 0 0 1 (by decide) (by decide))
      (Parabolic.diagonal_normalizes_block (@color r) 0 1 2 (by decide) (by decide))

abbrev FirstPairs (r : ℕ) := {p : First r × First r // p.1 ≠ p.2}
noncomputable instance (r : ℕ) : Fintype (FirstPairs r) := Fintype.ofFinite _

theorem firstPairs_nonempty (hr : 4 < r) : Nonempty (FirstPairs r) := by
  have h₀ : 0 < r := by omega
  have h₁ : 1 < r := by omega
  let a : First r := ⟨Sum.inl ⟨0,h₀⟩,rfl⟩
  let b : First r := ⟨Sum.inl ⟨1,h₁⟩,rfl⟩
  refine ⟨⟨(a,b),?_⟩⟩
  intro he
  have h := congrArg Fin.val (Sum.inl_injective (congrArg Subtype.val he))
  exact Nat.zero_ne_one h

variable {D E₀ : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E₀ n)] [∀ n, Module (ZMod 2) (E₀ n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E₀ (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (↑Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (↑Ω : Filter ℕ) D A.unit)

abbrev need (i : ℕ) := Fintype.card (D i)
abbrev amplifiedDim := dimensions dim (need (D := D))
abbrev AmplifiedUnitary (i : ℕ) :=
  unitary (TracialMatrixQuotient.M (amplifiedDim (dim := dim) (D := D)) i)

def firstRoots (i : ℕ) (p : FirstPairs r) : D i →+ Additive (AmplifiedUnitary (dim := dim) (D := D) i) :=
  ((reindexUnit dim (need (D := D)) i).comp
      (originalAmplification dim (need (D := D)) i)).toAdditive.comp
    ((A.T i p.val.1.val p.val.2.val).comp (A.includeD i).toAddMonoidHom)

theorem firstRoot_coordinate (i j : First r) (hij : i ≠ j) (a : ∀ n, D n) :
    let P := A.extensionInput coords hunit
    let d := amplifiedDim (dim := dim) (D := D)
    quotientAmplification dim (need (D := D)) Ω
        (firstHom P (gen i j hij (coeff coords (cls (↑Ω : Filter ℕ) D a)))) =
      TracialUnitaryQuotient.q (↑Ω : Filter ℕ) d
        (fun n => (firstRoots A n ⟨(i,j),hij⟩ (a n)).toMul) := by
  let P := A.extensionInput coords hunit
  have hh : color i.val ≤ color j.val := (i.property.trans j.property.symm).le
  change quotientAmplification dim (need (D := D)) Ω
    (firstHom P (gen i j hij (coeff coords (cls (↑Ω : Filter ℕ) D a)))) = _
  rw [firstHom_gen, ParabolicFromExtension.root_eq_poly P _ hh]
  change quotientAmplification dim (need (D := D)) Ω
    (A.extend coords hunit _ (coeff coords (cls (↑Ω : Filter ℕ) D a))).toMul = _
  rw [A.extend_coeff, mapGerm_cls, A.root_cls, quotientAmplification_q]
  rfl

end

end HaltingLCS.AuxiliaryGap.GermFirstBlock
