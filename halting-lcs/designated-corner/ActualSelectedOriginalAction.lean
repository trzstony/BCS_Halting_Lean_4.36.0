import ActualSelectedFixedKind
import ActualSelectedGroupCenter
import ActualSelectedParabolicGroup

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The original H+auxiliary subgroup is exactly the subgroup generated
by the mixed polar sections once their classes have been identified with
the extension's roots. -/
namespace HaltingLCS.ActualSelectedBlock

open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.AuxiliaryGap.Parabolic
open HaltingLCSExtendSplits
open ParabolicFromExtension (color)
open CornerBasisTransfer CornerWordTransport TracialQuotientAction

noncomputable section

section Table
variable {r : ℕ} {K A G L : Type} [Nonempty L] [Group G] [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [OrderedRoots (Index r) A G (@color r)]
variable (coeff : L → A) (aux : K → G)
variable (eval : (K ⊕ GermRootCoordinates.Pairs r) × L → G)

theorem fixed_mixed_table_group
    (hAux : ∀ k a, eval (.inl k,a) = aux k)
    (hRoot : ∀ (p : GermRootCoordinates.Pairs r) a,
      eval (.inr p,a) = root p.val.1 p.val.2 p.property.1 (coeff a)) :
    Subgroup.closure (Set.range eval) =
      selectedJointHGroup (r := r) (Set.range coeff) aux := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨k,a⟩,rfl⟩
    rcases k with k | p
    · rw [hAux]
      exact Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self k))
    · rw [hRoot]
      exact Subgroup.mem_sup_left
        (coefficient_root_mem (@color r) GermRootCoordinates.HPair (Set.range coeff)
          p.property.1 p.property.2 (Set.mem_range_self a))
  · unfold selectedJointHGroup
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,j,hij,b,hp,⟨a,rfl⟩,rfl⟩
      let p : GermRootCoordinates.Pairs r := ⟨(i,j),hij,hp⟩
      exact Subgroup.subset_closure ⟨(.inr p,a), hRoot p a⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨k,rfl⟩
      exact Subgroup.subset_closure ⟨(.inl k, Classical.choice inferInstance), hAux k _⟩

end Table

section Sections

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {D₀ : ℕ → Type} [∀ i, Nonempty (D₀ i)] [∀ i, Fintype (D₀ i)]
variable {K : Type} [Fintype K] [Nonempty K]
variable {Q : ∀ i, Matrix (I i) (I i) ℂ} (B : ∀ i, CornerCoordinates (Q i))
variable (V : ∀ i, (K × D₀ i) → CornerUnitary (Q i))
variable (Ω : Ultrafilter ℕ)
local notation "d" => cutDim B
local notation "G" => TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) d
local notation "MIX" => (fun i s => cornerUnitary (B i) (V i s))
local notation "emb" => embedUnits d (Ω : Filter ℕ)

set_option maxHeartbeats 1500000 in
theorem selected_mixed_commutant_of_table_group
    (H₀ : Subgroup G)
    (hTable : Subgroup.closure (Set.range (fun s : K × ((i : ℕ) → D₀ i) =>
      fixedKind Ω d MIX s.1 s.2)) = H₀) :
    relativeCommutant B V (Ω : Filter ℕ) = unitCentralizer (H₀.map emb) := by
  rw [actual_relativeCommutant_unitCentralizer]
  have hSet :
      Set.range (sectionUnit B V (Ω : Filter ℕ)) = emb '' Set.range (varyingKind Ω d MIX) := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨varyingKind Ω d MIX s,Set.mem_range_self _,rfl⟩
    · rintro ⟨g,⟨s,rfl⟩,rfl⟩
      exact ⟨s,rfl⟩
  rw [hSet, ← MonoidHom.map_closure, varyingKind_range, hTable]

end Sections

end
end HaltingLCS.ActualSelectedBlock
