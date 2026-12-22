import NativeKernelTwoStageResources
import NativeKernelEmittedWidths
import NativeKernelNestedViews
import NativeKernelFourierBudget

/-! The emitted nested view width is bounded directly on the concrete
occurrence lists, even when different slots name the same wire. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeKernelEmittedShortWidths

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open HaltingLCSKernelSampler.Chosen
open HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeKernelTwoStageResources
open HaltingLCS.NativeKernelEmittedWidths
open HaltingLCS.NativeKernelNestedViews
open HaltingLCS.NativeRootMassArithmetic (Fraction)

theorem view_width (x : NativeKernelViews.Input) :
    ∃ b : Fin 3, (NativeKernelViews.view x).2.2.1.length = slotWidth x.1.2.1 b := by
  unfold NativeKernelViews.view
  split_ifs
  · exact ⟨0,makeView_width 0 x⟩
  · exact ⟨1,makeView_width 1 x⟩
  · exact ⟨2,makeView_width 2 x⟩

theorem table_width (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ NativeKernelViews.table (c,μ)) :
    ∃ b : Fin 3, v.2.2.1.length = slotWidth c.2.1 b := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact view_width (c,d)

attribute [local irreducible] widths globalCount slotWidth
  NativeLegalLinearImage.imageBasis

private theorem flat_mem {x : Outer} {v : CoefficientView} (hv : v ∈ flattened x) :
    ∃ p ∈ x.2.zipIdx, ∃ t ∈ NativeKernelViews.table (inputFor p.1),
      flattenView (((widths x.2,globalCount x.1),(p.2,0)),(p.1,t)) = v := by
  unfold flattened at hv
  obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp hv
  unfold group at hv
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hv
  exact ⟨p,hp,t,ht,he⟩

private theorem flat_length (y : Before) :
    (flattenView y).2.2.1.length = ((y.2.2).2.2.1).length := by
  rcases y with ⟨⟨⟨ws,ng⟩,⟨i,j⟩⟩,outer,inner⟩
  simp only [flattenView,List.length_map]

private theorem flat_budget (y : Before) : (flattenView y).1 = y.2.1.1 := rfl

private theorem input_width (v : CoefficientView) :
    (inputFor v).1.2.1 = v.2.2.1.length := rfl

section
attribute [local irreducible] flattened group flattenView inputFor NativeKernelViews.table

theorem flattened_width (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ flattened (c.2.1,NativeKernelViews.table (c,μ))) :
    ∃ i j : Fin 3, v.2.2.1.length = slotWidth (slotWidth c.2.1 i) j := by
  obtain ⟨p,hp,t,ht,he⟩ := flat_mem (x := (c.2.1,NativeKernelViews.table (c,μ))) hv
  obtain ⟨i,hi⟩ := table_width c μ (v := p.1) (List.fst_mem_of_mem_zipIdx hp)
  obtain ⟨j,hj⟩ := table_width (inputFor p.1).1 (inputFor p.1).2 (v := t) ht
  refine ⟨i,j,?_⟩
  rw [input_width] at hj
  rw [← he,flat_length,hj,hi]

end

theorem shortTable_width (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ))) :
    ∃ i j : Fin 3, v.2.2.1.length = slotWidth (slotWidth c.2.1 i) j := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact flattened_width c μ (v := p.1) (List.fst_mem_of_mem_zipIdx hp)

theorem shortTable_logarithmic (c : NativeKernelViews.Context) (hc : 0 < c.2.1)
    (μ : List Fraction) {v : CoefficientView}
    (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ))) :
    v.2.2.1.length ≤ shortWidthFactor * gridSide c.2.1 := by
  obtain ⟨i,j,h⟩ := shortTable_width c μ hv
  rw [h]
  exact innerSlotWidth_numeric hc i j

theorem shortTable_mask_admitted (c : NativeKernelViews.Context) (hc : 0 < c.2.1)
    (μ : List Fraction) {v : CoefficientView}
    (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ)))
    {rank : ℕ} (hr : rank ≤ v.2.2.1.length) :
    NativeCodeMaskDraws.admitted (shortMaskBudget c.2.1,1,rank,1) := by
  obtain ⟨i,j,h⟩ := shortTable_width c μ hv
  rw [h] at hr
  exact shortMask_numeric hc i j hr



theorem table_readout_width (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ NativeKernelViews.table (c,μ)) :
    v.2.2.2.1.2.2.length = v.2.2.1.length := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  unfold NativeKernelViews.view
  split_ifs
  · exact makeView_readout_width 0 (c,d)
  · exact makeView_readout_width 1 (c,d)
  · exact makeView_readout_width 2 (c,d)

theorem shortTable_readout_width (x : Outer) {v : CoefficientView} (hv : v ∈ shortTable x) :
    v.2.2.2.1.2.2.length = v.2.2.1.length := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have h := List.fst_mem_of_mem_zipIdx hu
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hp
  change u.1.2.2.2.1.2.2.length = u.1.2.2.1.length
  rw [← he]
  change t.2.2.2.1.2.2.length = (t.2.2.1.map _).length
  rw [List.length_map]
  exact table_readout_width (inputFor p.1).1 (inputFor p.1).2 ht

/-- The emitted independent image basis has no more coefficients than
ordered output slots. This counts the actual list, not an abstract basis. -/
theorem imageBasis_rank_le (x : NativeLegalLinearImage.Input) :
    (NativeLegalLinearImage.imageBasis x).length ≤ x.2.2.length := by
  have h := (NativeLegalLinearImage.imageBasis_independent x).fintype_card_le_finrank
  simpa only [Fintype.card_fin,NativeBinarySelection.V,
    Module.finrank_fintype_fun_eq_card] using h

theorem shortTable_computedRank_admitted (c : NativeKernelViews.Context) (hc : 0 < c.2.1)
    (μ : List Fraction) {v : CoefficientView}
    (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ))) :
    NativeCodeMaskDraws.admitted
      (shortMaskBudget c.2.1,1,(NativeLegalLinearImage.imageBasis v.2.2.2.1).length,1) :=
  shortTable_mask_admitted c hc μ hv
    ((imageBasis_rank_le v.2.2.2.1).trans_eq (shortTable_readout_width _ hv))

/-- The flattened table preserves the budget from its actual outer
context; no independently supplied second-layer parameter remains. -/
theorem table_budget (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ NativeKernelViews.table (c,μ)) :
    v.1 = c.1 := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  unfold NativeKernelViews.view
  split_ifs <;> rfl

section
attribute [local irreducible] flattened group flattenView inputFor NativeKernelViews.table

theorem shortTable_budget (c : NativeKernelViews.Context) (μ : List Fraction)
    {v : CoefficientView} (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ))) :
    v.1 = c.1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  obtain ⟨q,hq,t,ht,he⟩ := flat_mem
    (x := (c.2.1,NativeKernelViews.table (c,μ))) (List.fst_mem_of_mem_zipIdx hp)
  change p.1.1 = c.1
  rw [← he,flat_budget]
  exact table_budget c μ (v := q.1) (List.fst_mem_of_mem_zipIdx hq)

end

attribute [local irreducible] shortWidthFactor

theorem shortMaskBudget_le (n : ℕ) :
    shortMaskBudget n ≤ NativeKernelFourierBudget.budget n := by
  unfold shortMaskBudget NativeKernelFourierBudget.budget HaltingLCSCodeRelations.comparisonWidthFactor
  exact Nat.pow_le_pow_right ((by decide : (0:ℕ) < 2).trans_le (sizeBase_ge_two n))
    (Nat.add_le_add_left (by omega : (1:ℕ) ≤ 3000000) shortWidthFactor)

attribute [local irreducible] NativeKernelFourierBudget.budget shortMaskBudget shortTable NativeKernelViews.table

private theorem shortTable_admitted_of_budget
    (c : NativeKernelViews.Context) (hc : 0 < c.2.1) (μ : List Fraction)
    (hbudget : shortMaskBudget c.2.1 ≤ c.1) {v : CoefficientView}
    (hv : v ∈ shortTable (c.2.1,NativeKernelViews.table (c,μ))) :
    NativeCodeMaskDraws.admitted
      (v.1,1,(NativeLegalLinearImage.imageBasis v.2.2.2.1).length,1) := by
  have ha := (NativeCodeMaskDraws.admitted_iff _).mp (shortTable_computedRank_admitted c hc μ hv)
  rw [shortTable_budget c μ hv]
  exact (NativeCodeMaskDraws.admitted_iff _).mpr (ha.trans hbudget)

/-- This is the budget actually passed by the packet program. In
particular every emitted short view admits the *full product* of the
legal coefficient masks and the two one-bit masks. -/
theorem shortTable_actualMask_admitted (n : ℕ) (hn : 0 < n) (rows : List (List Bool))
    (μ : List Fraction) {v : CoefficientView}
    (hv : v ∈ shortTable
      (n,NativeKernelViews.table ((NativeKernelFourierBudget.budget n,n,rows),μ))) :
    NativeCodeMaskDraws.admitted
      (v.1,1,(NativeLegalLinearImage.imageBasis v.2.2.2.1).length,1) := by
  exact shortTable_admitted_of_budget (NativeKernelFourierBudget.budget n,n,rows)
    hn μ (shortMaskBudget_le n) hv

end HaltingLCS.NativeKernelEmittedShortWidths

#print axioms HaltingLCS.NativeKernelEmittedShortWidths.shortTable_logarithmic
#print axioms HaltingLCS.NativeKernelEmittedShortWidths.shortTable_mask_admitted

#print axioms HaltingLCS.NativeKernelEmittedShortWidths.shortTable_computedRank_admitted

#print axioms HaltingLCS.NativeKernelEmittedShortWidths.shortTable_actualMask_admitted
