import NativeCVYInventory
import NativeCVYDenseLocations
import NativeCVYIndexedLaw
import NativeConcreteViewLaw

/-! The actual selected residue field and the runtime lists supply all
six ordinal codes used in the exact CVY occurrence-law comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 2048

namespace HaltingLCS.NativeCVYConcreteCodes

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYGeometryExact HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYIndexedLaw
open HaltingLCS.NativeConcreteViewLaw (zero_label)
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

noncomputable section

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

theorem label_positive (t : NonzeroParameter (K M)) : 0 < (label M t.val).val := by
  by_contra! h
  apply t.property
  apply (label M).injective
  apply Fin.ext
  rw [zero_label]
  omega

def punctureLabel : NonzeroParameter (K M) ≃ Fin (2^k-1) where
  toFun t := ⟨(label M t.val).val-1, by
    have ht := label_positive M t
    have hl := (label M t.val).isLt
    omega⟩
  invFun i := ⟨(label M).symm ⟨i.val+1,by have := i.isLt; omega⟩, by
    intro h
    have hx := congrArg (fun z : K M => (label M z).val) h
    rw [Equiv.apply_symm_apply,zero_label] at hx
    change i.val + 1 = 0 at hx
    omega⟩
  left_inv t := by
    apply Subtype.ext
    apply (label M).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have := label_positive M t
    simp only
    omega
  right_inv i := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    omega

theorem punctureLabel_succ (t : NonzeroParameter (K M)) :
    (label M t.val).val = (punctureLabel M t).val + 1 := by
  change (label M t.val).val = (label M t.val).val - 1 + 1
  have := label_positive M t
  omega

variable {n : ℕ} (S : Selected n) (locations : List PointWords)

local notation "F₀" => K S.modulus
local notation "k₀" => manuscriptFieldBits n
local notation "p₀" => manuscriptBudget n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "g₀" => geometry (n,locations)
local notation "c₀" => countsOf g₀

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

theorem modulus_eq : modulusWord n = residueBoolWord S.modulus := by
  unfold modulusWord
  rw [S.emitted]
  rfl

theorem fieldWords_order :
    fieldWords g₀ = List.ofFn (wire S.modulus ∘ (label S.modulus).symm) := by
  change scalars (profile (n,true)) = _
  unfold profile
  dsimp only
  rw [modulus_eq S]
  exact scalar_order_exact (d := s₀) S.modulus p₀ (manuscriptScalarBudget_admits (n,true))

theorem outerPoints_order :
    (outerSide g₀).2 = List.ofFn (fun i : Fin (2^(k₀*m₀)) =>
      List.ofFn (wire S.modulus ∘ pointDecode S.modulus m₀ i)) := by
  change ambient (profile (n,false)) = _
  unfold profile
  dsimp only
  rw [modulus_eq S]
  exact ambient_order_exact S.modulus p₀ (manuscriptBudget_admits (n,false))

theorem innerPoints_order :
    (innerSide g₀).2 = List.ofFn (fun i : Fin (2^(k₀*s₀)) =>
      List.ofFn (wire S.modulus ∘ pointDecode S.modulus s₀ i)) := by
  change ambient (profile (n,true)) = _
  unfold profile
  dsimp only
  rw [modulus_eq S]
  exact ambient_order_exact S.modulus p₀ (manuscriptBudget_admits (n,true))

include S in
theorem fieldSize_eq : fieldSize c₀ = 2^k₀ := by
  change (fieldWords g₀).length = _
  rw [fieldWords_order S, List.length_ofFn]

include S in
theorem outerPoints_eq : outerPoints c₀ = 2^(k₀*m₀) := by
  change (outerSide g₀).2.length = _
  rw [outerPoints_order S, List.length_ofFn]

include S in
theorem innerPoints_eq : innerPoints c₀ = 2^(k₀*s₀) := by
  change (innerSide g₀).2.length = _
  rw [innerPoints_order S, List.length_ofFn]

theorem profile_eq (b : Bool) :
    profile (n,b) = ((p₀,k₀,manuscriptDim (n,b)),residueBoolWord S.modulus) := by
  unfold profile
  rw [modulus_eq S]

def ordinaryCodes (b : Bool) :
    Fin (ordinaryLines (profile (n,b))).length ≃ LocalVerifierSampler.Line F₀ (manuscriptDim (n,b)) :=
  (finCongr (congrArg (fun x : Profile => (ordinaryLines x).length) (profile_eq S b))).trans
    (ordinaryLineEquiv S.modulus S.monic S.degree p₀ S.leading
      (manuscriptScalarBudget_admits (n,b)) (manuscriptBudget_admits (n,b)))

theorem ordinaryCodes_symm_val (b : Bool) (l : LocalVerifierSampler.Line F₀ (manuscriptDim (n,b))) :
    ((ordinaryCodes S b).symm l).val =
      ((ordinaryLineEquiv S.modulus S.monic S.degree p₀ S.leading
        (manuscriptScalarBudget_admits (n,b)) (manuscriptBudget_admits (n,b))).symm l).val :=
  rfl

def codes : Codes F₀ m₀ s₀ c₀ where
  outerLine := ordinaryCodes S false
  outerPoint := (finCongr (outerPoints_eq S locations)).trans (pointDecode S.modulus m₀)
  innerLine := ordinaryCodes S true
  innerPoint := (finCongr (innerPoints_eq S locations)).trans (pointDecode S.modulus s₀)
  scalar := (finCongr (fieldSize_eq S locations)).trans (label S.modulus).symm
  nonzero := (finCongr (congrArg (fun t : ℕ => t-1) (fieldSize_eq S locations))).trans (punctureLabel S.modulus).symm
  zero_code := zero_label S.modulus
  nonzero_code := punctureLabel_succ S.modulus

end

end HaltingLCS.NativeCVYConcreteCodes

#print axioms HaltingLCS.NativeCVYConcreteCodes.codes
