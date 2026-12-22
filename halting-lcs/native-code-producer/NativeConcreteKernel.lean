import NativePartialNodesExact
import NativeBinaryNullspaceBasis
import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelFieldChoice
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel

/-! One actual kernel-code layer: use the exact native modulus, consecutive
field-coordinate names, canonical partial slots and the given binary
check rows. The source verifier is a real ConcreteData instance, not
a list of supplied packet matrices or an opaque chosen field. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace HaltingLCS.NativeConcreteKernel

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSCodeView HaltingLCSKernelSampler
open HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open Tuple Polynomial
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open scoped BigOperators Matrix

noncomputable section

def paddedChecks (n : ℕ) (mat : List Row) (i j : Fin n) : Bit :=
  rowVec n (mat.getD i.val []) j

theorem paddedChecks_iff (n : ℕ) (mat : List Row) (hmat : mat.length ≤ n) (x : Word n) :
    (∀ i, ∑ j, paddedChecks n mat i j * x j = 0) ↔ x ∈ equations n mat := by
  rw [mem_equations]
  constructor
  · intro h r hr
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    let j : Fin n := ⟨i.val,i.isLt.trans_le hmat⟩
    have he : mat.getD j.val [] = r := (List.getD_eq_getElem _ _ i.isLt).trans hi
    have hRow := h j
    change rowVec n (mat.getD j.val []) ⬝ᵥ x = 0 at hRow
    rwa [he] at hRow
  · intro h i
    change rowVec n (mat.getD i.val []) ⬝ᵥ x = 0
    by_cases hi : i.val < mat.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · have he : mat.getD i.val [] = [] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [he]
      simp [dotProduct, rowVec]

def singletonSlot : Unit ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩

def actualSlotIndex (h m : ℕ) : PartialSlot (Fin h) m ≃ Fin (partialNodeCount h m) :=
  ((Equiv.sumCongr singletonSlot
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv).trans
    (finCongr (by rw [partialNodeCount_eq]; omega))

def actualTagIndex (m : ℕ) : HonestTag m ≃ Fin (1 + (m + 1)) :=
  (Equiv.sumCongr singletonSlot (Equiv.refl _)).trans finSumFinEquiv

abbrev K {k : ℕ} (M : Vector Bit (k + 1)) := AdjoinRoot (Modulus M)

variable {k : ℕ} (M : Vector Bit (k + 1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def label : K M ≃ Fin (2^k) := fieldLabel M (Fact.out) (Fact.out)

local instance nativeFintype : Fintype (K M) := Fintype.ofEquiv _ (label M).symm
local instance nativeDecEq : DecidableEq (K M) := Classical.decEq _

theorem nativeField_card : Fintype.card (K M) = 2^k := Fintype.card_congr (label M) |>.trans (Fintype.card_fin _)

def firstLabels {s : ℕ} (hs : s ≤ Fintype.card (K M)) : Fin s ↪ K M :=
  (Fin.castLEEmb (hs.trans_eq (nativeField_card M))).trans (label M).symm.toEmbedding

def lambda (hk : 0 < k) : K M →ₗ[Bit] Bit :=
  (LinearMap.proj (⟨0,hk⟩ : Fin k)).comp (coefficientBasis M (Fact.out) (Fact.out)).toLinearMap

theorem lambda_one (hk : 0 < k) : lambda M hk 1 = 1 := by
  change coefficientBasis M (Fact.out) (Fact.out) 1 ⟨0,hk⟩ = _
  rw [← residueOne_decode M hk, coefficientBasis_decode]
  change (Vector.ofFn (fun i : Fin k => if i.val = 0 then (1 : Bit) else 0))[0]'hk = 1
  rw [Vector.getElem_ofFn]
  rfl

def wire (x : K M) : List Bool :=
  residueBoolWord (residueEncode M (Fact.out) (Fact.out) x)

theorem firstLabels_wire {s : ℕ} (hs : s ≤ Fintype.card (K M)) (i : Fin s) :
    wire M (firstLabels M hs i) = Cslib.BitString.lowBits k i.val := by
  let j : Fin (2^k) := Fin.castLE (hs.trans_eq (nativeField_card M)) i
  change residueBoolWord (residueEncode M (Fact.out) (Fact.out) ((label M).symm j)) =
    Cslib.BitString.lowBits k j.val
  symm
  apply Cslib.BitString.lsbValue_injective (by simp [Cslib.BitString.lowBits, residueBoolWord])
  rw [Cslib.BitString.lsbValue_lowBits j.isLt, Cslib.BitString.lsbValue_eq_foldr_bit]
  change j.val = Turing.MultiTapeTM.ofBits (residueBoolWord
    (residueEncode M (Fact.out) (Fact.out) ((label M).symm j)))
  rw [fieldLabel_exact]
  exact congrArg Fin.val ((label M).apply_symm_apply j).symm

theorem dims (n : ℕ) : 0 < Chosen.gridDimension n ∧ n ≤ Chosen.gridSide n ^ Chosen.gridDimension n :=
  ⟨Chosen.gridDimension_pos n, Chosen.capacity n⟩

def place {n : ℕ} : Fin n ↪ Grid (Chosen.gridSide n) (Chosen.gridDimension n) :=
  (Fin.castLEEmb (dims n).2).trans finFunctionFinEquiv.symm.toEmbedding

/-- All data which affect the actual run are explicit arithmetic objects;
the reference constructor is used only for its field-size proof fields. -/
def data (n : ℕ) (mat : List Row) (hk : 0 < k)
    (hroom : fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K M)) :
    ConcreteData (K M) (K M) (Fin n) n (Chosen.gridDimension n) (partialNodeCount (Chosen.gridSide n) (Chosen.gridDimension n)) (Chosen.gridSide n) := by
  let old := concreteForCode (F := K M) (equations n mat) (dims n).1 (dims n).2 hroom
  have hg : Chosen.gridSide n ≤ Fintype.card (K M) := by
    simpa using Fintype.card_le_of_injective _ (old.grid.injective)
  have ht : 1 + (Chosen.gridDimension n+1) ≤ Fintype.card (K M) := by
    rw [← Fintype.card_fin (1+(Chosen.gridDimension n+1)), ← Fintype.card_congr (actualTagIndex (Chosen.gridDimension n))]
    exact Fintype.card_le_of_injective _ (old.gamma.injective)
  exact { old with
    grid := firstLabels M hg
    gamma := (actualTagIndex (Chosen.gridDimension n)).toEmbedding.trans (firstLabels M ht)
    nodes := firstLabels M (Nat.le_of_lt old.punctured)
    order := (actualSlotIndex (Chosen.gridSide n) (Chosen.gridDimension n)).symm
    row := place
    col := place
    matrix := paddedChecks n mat
    lambda := lambda M hk
    lambda_one := lambda_one M hk
    bit := binaryRead
    bit_injective := binaryRead_injective
    encode := fieldEncode (lambda M hk)
    half := fieldEncode_half (lambda M hk) (lambda_one M hk) }

theorem data_concrete_correct (n : ℕ) (mat : List Row) (hmat : mat.length ≤ n) (hk : 0 < k)
    (hroom : fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K M)) (μ : PMF (Fin n)) :
    let D := data M n mat hk hroom
    Robust D.viewData.views (law (by omega) μ) (equations n mat) μ D.viewData.inputNames concreteConstant ∧
      ∀ x ∈ equations n mat, ∀ q, restrict D.viewData.views q (D.honestTable x) ∈ D.viewData.views.legal q := by
  let D := data M n mat hk hroom
  change Robust D.viewData.views (law (by omega) μ) (equations n mat) μ D.viewData.inputNames concreteConstant ∧ _
  refine ⟨concreteRobust D _ μ (fun y hy => (paddedChecks_iff n mat hmat y).mp hy), ?_⟩
  intro x hx q
  exact honest_legal D x ((paddedChecks_iff n mat hmat x).mpr hx) q

/-- The checked native point-generation procedure on the genuine first-layer
data produces the literal partial point list, preserving occurrences. -/
theorem data_partial_nodes (n : ℕ) (mat : List Row) (hk : 0 < k)
    (hroom : fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K M))
    (i j : Pt (K M) (Chosen.gridDimension n)) :
    let D := data M n mat hk hroom
    let gamma := (D.gamma ∘ Sum.inr)
    HaltingLCS.NativePartialNodes.nodes
      (HaltingLCS.NativePartialNodes.fromPartial (wire M) D.grid (D.gamma (.inl ())) gamma i j) =
      (HaltingLCS.NativePartialNodes.slots (Chosen.gridSide n) (Chosen.gridDimension n)).map
        (fun s => HaltingLCS.NativePartialNodes.encodePoint (wire M)
          (partialPoints D.grid (D.gamma (.inl ())) gamma i j s)) :=
  HaltingLCS.NativePartialNodes.nodes_exact _ _ _ _ _ _

end

end HaltingLCS.NativeConcreteKernel

#print axioms HaltingLCS.NativeConcreteKernel.firstLabels_wire
#print axioms HaltingLCS.NativeConcreteKernel.data_concrete_correct
#print axioms HaltingLCS.NativeConcreteKernel.data_partial_nodes
