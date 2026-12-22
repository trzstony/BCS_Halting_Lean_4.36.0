import ActualSelectedOriginalAction
import ActualSelectedRootLookup

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

/-! Use the fixed-kind aliases on the selected mixed polars to identify
the exact relative commutant needed by the selected action bundle. -/
namespace HaltingLCS.ActualSelectedBlock

open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap
open HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendSplits
open HaltingLCSExtendCornerGerm HaltingLCSExtendWords.Base
open CornerBasisTransfer CornerWordTransport TracialQuotientAction
open ParabolicFromExtension (color)

noncomputable section

variable {I D E : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)] [∀ i, Fintype (D i)]
variable [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)]
variable {K S : Type} [Fintype K] [Nonempty K] {r : ℕ} {hr : 4 < r}
variable (Ω : Ultrafilter ℕ)
variable (Q : ∀ i, Matrix (I i) (I i) ℂ) (B : ∀ i, CornerCoordinates (Q i))
variable (R : CornerRoots (Ω : Filter ℕ) (fun i => rank (B i)) D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) D R.unit)

local notation "dd" => fun i : ℕ => rank (B i)
local notation "GG" => TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) dd
local notation "A" => R.extensionInput coords hunit
local notation "B₀" => Set.range (originalCoeffSection Ω coords)

local instance binaryChar : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

theorem selected_original_mixed_unitCentralizer
    (V : ∀ i, ((K ⊕ GermRootCoordinates.Pairs r) × D i) → CornerUnitary (Q i))
    (aux : K → GG)
    (hAux : ∀ t (a : ∀ i, D i),
      fixedKind Ω dd (fun i s => cornerUnitary (B i) (V i s)) (.inl t) a = aux t)
    (hH : ∀ (p : GermRootCoordinates.Pairs r) (a : ∀ i, D i),
      fixedKind Ω dd (fun i s => cornerUnitary (B i) (V i s)) (.inr p) a =
        TracialUnitaryQuotient.q (Ω : Filter ℕ) dd
          (fun i => R.T i p.val.1 p.val.2 (R.includeD i (a i)))) :
    let _ := ParabolicFromExtension.orderedRoots A
    relativeCommutant B V (Ω : Filter ℕ) =
      unitCentralizer (Subgroup.map (embedUnits dd (Ω : Filter ℕ))
        (selectedJointHGroup (r := r) B₀ aux)) := by
  let _ := ParabolicFromExtension.orderedRoots A
  let _ (i : ℕ) : Nonempty (D i) := ⟨0⟩
  let U (i : ℕ) (s : (K ⊕ GermRootCoordinates.Pairs r) × D i) := cornerUnitary (B i) (V i s)
  let eval (s : (K ⊕ GermRootCoordinates.Pairs r) × (∀ i, D i)) : GG :=
    fixedKind Ω dd U s.1 s.2
  have hHS (p : GermRootCoordinates.Pairs r) (a : ∀ i, D i) :
      eval (.inr p,a) = Parabolic.root p.val.1 p.val.2 p.property.1 (originalCoeffSection Ω coords a) :=
    (hH p a).trans (ordered_root_original_section Ω dd R coords hunit p.property.1
      (GermRootCoordinates.pair_allowed p) a).symm
  exact selected_mixed_commutant_of_table_group B V Ω _
    (fixed_mixed_table_group (originalCoeffSection Ω coords) aux eval hAux hHS)

theorem original_aux_commutes_from_sections
    (aux : K → GG)
    (hComm : ∀ t (i j : Index r) (_hij : i ≠ j) (a : ∀ n, D n),
      (PPair i j ∨ GermRootCoordinates.HPair i j) →
      Commute (TracialUnitaryQuotient.q (Ω : Filter ℕ) dd
        (fun n => R.T n i j (R.includeD n (a n)))) (aux t))
    (t : K) (i j : Index r) (hij : i ≠ j) (a : BinaryAlgebra S)
    (h : PPair i j ∨ GermRootCoordinates.HPair i j) (ha : a ∈ B₀) :
    Commute (ParabolicFromExtension.root A i j hij a) (aux t) := by
  have hle : color i ≤ color j := by
    rcases h with ⟨hi,hj⟩ | hp
    · exact (hi.trans hj.symm).le
    · exact GermRootCoordinates.pair_allowed ⟨(i,j),hij,hp⟩
  obtain ⟨a,rfl⟩ := ha
  rw [ordered_root_original_section Ω dd R coords hunit hij hle a]
  exact hComm t i j hij a h

end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.selected_original_mixed_unitCentralizer
#print axioms HaltingLCS.ActualSelectedBlock.original_aux_commutes_from_sections
