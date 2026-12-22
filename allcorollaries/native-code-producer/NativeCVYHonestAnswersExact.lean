import NativeCVYHonestState
import NativeCVYHonestSampleLaw
import NativeCVYHonestGridModel

/-! The native honest answers are the manuscript's polynomial answers
under the actual scalar order and affine point exposures. The lookup
equalities are kept explicit here so the occurrence decoder can supply
them directly without needing identical implementations of the sampler. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestAnswers

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (Outer)
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeAffine
open HaltingLCS.NativeConcreteKernel
open NativeKernelPaddedInterpolation (Word Words)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
variable {k m s : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
variable [CharP (K M) 2]
local notation "Q" => K M
local notation "w" => wire M
local notation "q" => (2^k)
local notation "coeffLimit" => (Fintype.card Q - 1)


section ActualResource

open NativeCVYHonestState NativeCVYLines

variable {n : ℕ} (S : NativeCVYGeometryExact.Selected n)
local notation "E" => K S.modulus
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = manuscriptFieldBits n) := ⟨S.degree⟩


theorem actualScalarFidelity : ScalarFidelity S.modulus (actualGeom n) := by
  refine ⟨actualGeom_field S, ?_⟩
  change scalars (NativeCVYInventory.profile (n,true)) = _
  unfold NativeCVYInventory.profile NativeCVYInventory.modulusWord
  rw [S.emitted, Option.getD_some]
  exact NativeCVYGeometryExact.scalar_order_exact S.modulus (manuscriptBudget n)
    (manuscriptScalarBudget_admits (n,true))


theorem actual_coefficient_room :
    2^(bitInnerDim n) ≤ Fintype.card E - 1 ∧
      bitInnerDim n + 1 ≤ Fintype.card E - 1 ∧
      bitOuterDegree n < Fintype.card E - 1 := by
  let b := bitOuterTestDegree n
  let s := bitInnerDim n
  have hB : b = s * 2^(s-1) := rfl
  have hs := bitInnerDim_pos n
  have hd : bitOuterDegree n ≤ b := degree_le_bitLiftBound _
  have hbs : bitInnerDim n ≤ b := by
    rw [hB]
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left s (Nat.one_le_pow (s-1) 2 (by decide)))
  have he : 2^s ≤ 2*b := by
    conv_lhs => rw [show s = (s-1)+1 by omega, Nat.pow_succ]
    rw [hB]
    have hh := Nat.mul_le_mul_left (2^(s-1)) (show 1 ≤ s by omega)
    simp only [Nat.mul_one] at hh
    exact (Nat.mul_le_mul_right 2 hh).trans_eq (by ac_rfl)
  have hcard : manuscriptTarget n ≤ Fintype.card E := by
    rw [nativeField_card]
    exact Nat.le_pow_clog (by decide) _
  have hreq : 8 * (bitOuterDim n + bitInnerDim n + 1) * (b+1)^2 ≤ Fintype.card E :=
    (le_max_right _ _).trans hcard
  have hlarge : 8*(b+1) ≤ Fintype.card E := by
    calc
      _ ≤ 8*1 * (b+1)^2 := by
        simp only [Nat.mul_one]
        apply Nat.mul_le_mul_left
        nlinarith
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans hreq
  have h₂ : 2*b ≤ Fintype.card E - 1 := by omega
  exact ⟨he.trans h₂,(Nat.succ_le_succ hbs).trans (by omega),by omega⟩


theorem actual_width_positive : 0 < manuscriptFieldBits n := by
  unfold manuscriptFieldBits
  apply Nat.clog_pos (by decide : 1 < 2)
  exact (show 1 < bitGridSide n by have h := bitGridSide_ge_four n; omega).trans_le
    (le_max_left _ _)

def actualAssignment (n : ℕ) (bits : Word) : State := (stateFromWidth n,bits)

theorem actualGridWord_exact (bits : Word) (x : Fin (bitOuterDim n) → E) :
    NativeCVYHonestGrid.gridWord ((actualAssignment n bits).1.2,bits,List.ofFn (wire S.modulus ∘ x)) =
      wire S.modulus (MvPolynomial.eval x (gridPolynomial S bits)) := by
  change NativeCVYHonestGrid.gridWord (grid (n,actualGeom n),bits,List.ofFn (wire S.modulus ∘ x)) = _
  rw [actualGeom_grid S]
  exact NativeCVYHonestGrid.gridWord_exact S.modulus _ _ _ bits x
    (firstLabels S.modulus (NativeCVYDenseLocations.grid_room S.modulus)).injective
    (actual_width_positive (n := n)) (manuscriptScalarBudget_admits (n,true))

theorem actualOuterValue_exact (bits : Word) (key : Outer) (x v : Fin (bitOuterDim n) → E)
    (hPoint : ∀ i : Fin (2^manuscriptFieldBits n),
      outerPointWord ((actualAssignment n bits,key),i.val) =
        List.ofFn (wire S.modulus ∘ (x + scalar S.modulus i • v)))
    (i : Fin (2^manuscriptFieldBits n)) :
    NativeCVYHonestGrid.gridWord ((actualAssignment n bits).1.2,bits,
      outerPointWord ((actualAssignment n bits,key),i.val)) =
      wire S.modulus ((restrictLine (gridPolynomial S bits) x v).eval (scalar S.modulus i)) := by
  rw [hPoint i,actualGridWord_exact S bits,eval_restrictLine]
  rfl

theorem actualOuterBob_exact (bits : Word) (i : ℕ) (x : Fin (bitOuterDim n) → E)
    (hPoint : (outerSide (actualGeom n)).2.getD i [] = List.ofFn (wire S.modulus ∘ x)) :
    bobAnswer (actualAssignment n bits,.inr (.inl i)) =
      wire S.modulus (MvPolynomial.eval x (gridPolynomial S bits)) := by
  change NativeCVYHonestGrid.gridWord (grid (n,actualGeom n),bits,(outerSide (actualGeom n)).2.getD i []) = _
  rw [hPoint]
  exact actualGridWord_exact S bits x


end ActualResource
end
end HaltingLCS.NativeCVYHonestAnswers

#print axioms HaltingLCS.NativeCVYHonestAnswers.actualOuterValue_exact
