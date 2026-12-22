import NativeLegalLinearImage
import NativeKernelLineTable
import NativeKernelLinkImage

/-! Canonical bit-slot image transport and the common polynomial
readout row. All three outer kernel branches use this same finite
linear algebra; only their constraint and slot tables differ. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelBranchImagesCore

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeKernelLineTable HaltingLCS.NativeKernelLinkImage
open CVY Tuple HaltingLCSKernelSampler
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns
open scoped BigOperators Matrix

noncomputable section

def atWidth {T : Type} {w : ℕ} (slots : T ≃ Fin w) (cols : List Row)
    (hc : cols.length = w) : T ≃ Fin cols.length :=
  slots.trans (finCongr hc.symm)

def orderedSpace {T : Type} {w : ℕ} (slots : T ≃ Fin w) (C : Submodule F₂ (T → F₂)) :
    Submodule F₂ (V w) := C.comap (LinearMap.pi fun t => LinearMap.proj (slots t))

theorem orderedSpace_mem {T : Type} {w : ℕ} (slots : T ≃ Fin w) (C : Submodule F₂ (T → F₂))
    (b : V w) : b ∈ orderedSpace slots C ↔ (b ∘ slots) ∈ C := Iff.rfl

theorem ordered_image {T : Type} (n : ℕ) (mat cols : List Row) (slots : T ≃ Fin cols.length)
    (C : Submodule F₂ (T → F₂)) (ans : V n → T → F₂)
    (hm : ∀ r ∈ mat, r.length = n) (hc : ∀ r ∈ cols, r.length = n)
    (hleg : ∀ w, w ∈ C ↔ ∃ a ∈ equations n mat, ans a = w)
    (hread : ∀ a t, NativeLegalLinearImage.readout n cols a (slots t) = ans a t) :
    rowSpace cols.length (NativeLegalLinearImage.imageBasis (n,mat,cols)) = orderedSpace slots C := by
  rw [NativeLegalLinearImage.imageBasis_span n mat cols hm hc]
  ext b
  rw [orderedSpace_mem,hleg,Submodule.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,funext (fun t => (hread a t).symm)⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_⟩
    funext j
    have ht := hread a (slots.symm j)
    rw [slots.apply_symm_apply] at ht
    rw [ht,congrFun h (slots.symm j)]
    simp

theorem equations_nil (n : ℕ) : equations n [] = ⊤ := by
  ext v
  simp [mem_equations]

theorem flatten_product {A : Type} {a b : ℕ} (f : Fin a × Fin b → A) :
    ((List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f (i,j))).flatten =
      List.ofFn (f ∘ finProdFinEquiv.symm) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*b+j.val < a*b) :
      (⟨i.val*b+j.val,h⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*b+j.val = j.val+b*i.val
    ac_rfl
  change f (i,j) = f (finProdFinEquiv.symm ⟨_,_⟩)
  rw [he,Equiv.symm_apply_apply]

theorem flatMap_product {A : Type} {a b : ℕ} (f : Fin a × Fin b → A) :
    (List.finRange a).flatMap (fun i => (List.finRange b).map (fun j => f (i,j))) =
      List.ofFn (f ∘ finProdFinEquiv.symm) := by
  simp only [List.flatMap_def,← List.ofFn_eq_map]
  exact flatten_product f

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def entry (hk : 0 < k) (d : ℕ) (t b : K M) (j : Fin (d+1) × Fin k) : Bit :=
  fieldEncode (lambda M hk) b (residueDecode M (basisVector j.2) * t ^ j.1.val)

theorem columnRow_indexed (hk : 0 < k) (d : ℕ) (t b : K M) :
    columnRow M hk d t b =
      List.ofFn (fun j : Fin ((d+1)*k) => binaryRead (entry M hk d t b (finProdFinEquiv.symm j))) := by
  exact flatten_product (fun a : Fin (d+1) × Fin k => binaryRead (entry M hk d t b a))

theorem columnRow_size (hk : 0 < k) (d : ℕ) (t b : K M) :
    (columnRow M hk d t b).length = (d+1)*k := by rw [columnRow_indexed]; simp

theorem binaryRead_bitValue (b : Bit) : bitValue (binaryRead b) = b := by
  rcases (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) b with rfl | rfl <;> rfl

theorem columnRow_coeff (hk : 0 < k) (d : ℕ) (t b : K M) (i : Fin ((d+1)*k)) :
    rowVec ((d+1)*k) (columnRow M hk d t b) i = entry M hk d t b (finProdFinEquiv.symm i) := by
  rw [columnRow_indexed]
  rw [rowVec_getElem (by simp)]
  rw [List.getElem_ofFn,binaryRead_bitValue]

theorem columnRow_dot (hk : 0 < k) (d : ℕ) (t b : K M) (a : V ((d+1)*k)) :
    rowVec ((d+1)*k) (columnRow M hk d t b) ⬝ᵥ a =
      readBit M hk (a ∘ finProdFinEquiv) t b := by
  rw [dotProduct,readBit_apply]
  simp only [columnRow_coeff M hk d t b]
  change _ = ∑ i : Fin (d+1), ∑ j : Fin k,
    a (finProdFinEquiv (i,j)) * entry M hk d t b (i,j)
  rw [← Fintype.sum_prod_type (fun p : Fin (d+1) × Fin k => a (finProdFinEquiv p) * entry M hk d t b p)]
  apply Fintype.sum_equiv finProdFinEquiv.symm
  intro j
  rw [Equiv.apply_symm_apply,mul_comm]

theorem readout_at_column (hk : 0 < k) (d : ℕ) (t b : K M) (a : V ((d+1)*k))
    (cols : List Row) (j : Fin cols.length) (hj : cols.get j = columnRow M hk d t b) :
    NativeLegalLinearImage.readout ((d+1)*k) cols a j =
      readBit M hk (a ∘ finProdFinEquiv) t b := by
  change rowVec ((d+1)*k) (cols.get j) ⬝ᵥ a = _
  rw [hj,columnRow_dot]

end
end HaltingLCS.NativeKernelBranchImagesCore

#print axioms HaltingLCS.NativeKernelBranchImagesCore.ordered_image
#print axioms HaltingLCS.NativeKernelBranchImagesCore.readout_at_column
