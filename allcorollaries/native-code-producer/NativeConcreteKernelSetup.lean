import NativeConcreteKernel
import NativeKernelParameters

/-! Instantiate the exact native kernel verifier on the modulus actually
emitted by the deterministic, polynomial-bit-time field setup. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeConcreteKernelSetup

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView CVY Tuple
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open ProjectionPCPFieldBitNativeCodec
open Turing.MultiTapeTM

noncomputable section

theorem native_target_exact (n : ℕ) :
    fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) = kernelTarget n := by
  have hm : kernelM n + kernelM n + 1 + 1 = 2 * kernelM n + 2 := by omega
  change max (8 * (kernelLocations n + 1) * (kernelDegree n + 1))
    (8 * (kernelM n + kernelM n + 1 + 1) * (kernelDegree n + 1) ^ 2) = kernelTarget n
  simp only [kernelTarget, hm]

structure Selected (n : ℕ) where
  modulus : Vector Bit (fieldWidth (kernelTarget n) + 1)
  emitted : (kernelFieldSetup n).2.1 = some (residueBoolWord modulus)
  monic : (Modulus modulus).Monic
  irreducible : Irreducible (Modulus modulus)
  degree : (Modulus modulus).natDegree = fieldWidth (kernelTarget n)

theorem exists_emitted (n : ℕ) : Nonempty (Selected n) := by
  obtain ⟨M, hm, hmonic, hirr, hd⟩ := fieldSetup_correct (kernelTarget n)
  exact ⟨⟨M, hm, hmonic, hirr, hd⟩⟩

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = fieldWidth (kernelTarget n)) := ⟨S.degree⟩

theorem exact_room :
    fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K S.modulus) := by
  rw [native_target_exact, nativeField_card]
  exact (le_max_right 2 _).trans (target_le_order _)

def actual (mat : List Row) :=
  data S.modulus n mat (fieldWidth_pos (kernelTarget n)) (exact_room S)

/-- Both guarantees apply to the actual lookup-free residue presentation,
for every choice of weighted input-coordinate law. -/
theorem actual_correct (mat : List Row) (hmat : mat.length ≤ n) (μ : PMF (Fin n)) :
    let D := actual S mat
    Robust D.viewData.views (law (by omega) μ) (equations n mat) μ D.viewData.inputNames concreteConstant ∧
      ∀ x ∈ equations n mat, ∀ q, restrict D.viewData.views q (D.honestTable x) ∈ D.viewData.views.legal q :=
  data_concrete_correct S.modulus n mat hmat (fieldWidth_pos (kernelTarget n)) (exact_room S) μ

end

end HaltingLCS.NativeConcreteKernelSetup

#print axioms HaltingLCS.NativeConcreteKernelSetup.native_target_exact
#print axioms HaltingLCS.NativeConcreteKernelSetup.exists_emitted
#print axioms HaltingLCS.NativeConcreteKernelSetup.actual_correct
