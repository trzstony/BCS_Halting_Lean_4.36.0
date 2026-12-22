import NativeConcreteKernel

/-! The executable partial-node list is also the exact finite coordinate
order used by the genuine first-layer `ConcreteData` instance. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeConcreteKernelOrder

open HaltingLCS.NativeConcreteKernel HaltingLCS.NativePartialNodes
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView CVY Tuple
open HaltingLCS.NativeCoefficientRows
open ProjectionPCPFieldBitNativeCodec

noncomputable section

private theorem ofFn_congr_fin {A : Type} {a b : ℕ} (e : a = b) (f : Fin a → A) :
    List.ofFn (f ∘ (finCongr e).symm) = List.ofFn f := by
  subst b
  rfl

private theorem ofFn_sum {A : Type} {a b : ℕ} (f : Fin a ⊕ Fin b → A) :
    List.ofFn (f ∘ finSumFinEquiv.symm) =
      List.ofFn (f ∘ Sum.inl) ++ List.ofFn (f ∘ Sum.inr) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_castAdd i)
  · apply congrArg List.ofFn
    funext j
    exact congrArg f (finSumFinEquiv_symm_apply_natAdd j)

private theorem ofFn_prod {A : Type} {a b : ℕ} (f : Fin a × Fin b → A) :
    List.ofFn (f ∘ finProdFinEquiv.symm) =
      (List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => f (i,j))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val * b + j.val < a*b) :
      (⟨i.val * b + j.val,h⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  change f (finProdFinEquiv.symm (⟨_,_⟩ : Fin (a*b))) = _
  rw [he, Equiv.symm_apply_apply]

private theorem attach_range (m : ℕ) :
    (List.range m).attach = List.ofFn (fun i : Fin m => (⟨i.val, List.mem_range.mpr i.isLt⟩ :
      {j // j ∈ List.range m})) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  apply Subtype.ext
  simp

private def rawSlotIndex (h m : ℕ) : PartialSlot (Fin h) m ≃ Fin (1 + ((m+1)+m*h)) :=
  (Equiv.sumCongr singletonSlot
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

theorem actualSlotIndex_order (h m : ℕ) :
    List.ofFn (actualSlotIndex h m).symm = slots h m := by
  have hp : 1 + ((m+1)+m*h) = partialNodeCount h m := by
    rw [partialNodeCount_eq]
    omega
  change List.ofFn ((rawSlotIndex h m).symm ∘ (finCongr hp).symm) = slots h m
  rw [ofFn_congr_fin]
  change List.ofFn ((Equiv.sumCongr singletonSlot
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).symm ∘
      finSumFinEquiv.symm) = slots h m
  rw [ofFn_sum]
  change [Sum.inl ()] ++ List.ofFn ((Sum.inr ∘ (Equiv.sumCongr (Equiv.refl _)
    finProdFinEquiv).symm) ∘ finSumFinEquiv.symm) = slots h m
  rw [ofFn_sum, slots]
  change [Sum.inl ()] ++ (List.ofFn (fun t : Fin (m+1) => Sum.inr (Sum.inl t)) ++
    List.ofFn ((fun x : Fin m × Fin h => Sum.inr (Sum.inr x)) ∘ finProdFinEquiv.symm)) = _
  rw [ofFn_prod, attach_range, List.flatMap_def, List.map_ofFn]
  rfl

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k + 1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

theorem actual_point_list (n : ℕ) (mat : List Row) (hk : 0 < k)
    (hroom : fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K M))
    (i j : Pt (K M) (Chosen.gridDimension n)) :
    let D := data M n mat hk hroom
    nodes (fromPartial (wire M) D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr) i j) =
      List.ofFn (encodePoint (wire M) ∘ D.pointList (Fin.addCases i j)) := by
  dsimp only
  rw [data_partial_nodes M n mat hk hroom i j]
  let D := data M n mat hk hroom
  change (slots (Chosen.gridSide n) (Chosen.gridDimension n)).map
    (fun s => encodePoint (wire M) (partialPoints D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr) i j s)) = _
  rw [← actualSlotIndex_order, List.map_ofFn]
  apply congrArg List.ofFn
  funext x
  change encodePoint (wire M)
    (partialPoints D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr) i j (D.order x)) =
    encodePoint (wire M) (D.pointList (Fin.addCases i j) x)
  rw [ConcreteData.pointList, indexedPartial]
  simp only [Fin.addCases_left, Fin.addCases_right]

end

end HaltingLCS.NativeConcreteKernelOrder

#print axioms HaltingLCS.NativeConcreteKernelOrder.actualSlotIndex_order
#print axioms HaltingLCS.NativeConcreteKernelOrder.actual_point_list
