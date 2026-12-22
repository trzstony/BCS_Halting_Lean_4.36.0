import NativeKernelHonestTable
import NativeConcreteViewLaw

/-! The emitted raw assignment is the canonical-name transport of the
pinned honest table. This is the word used to obtain the actual first
kernel's legal local answers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

namespace HaltingLCS.NativeKernelHonestTable

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSKernelCode HaltingLCSCodeView CVY Tuple
open ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeBinarySelection (rowVec)
open HaltingLCS.NativeBinaryNullspace (equations)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "m₀" => Chosen.gridDimension n
local notation "d₀" => ((m₀ + m₀) + 1)
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat
local notation "raw" => ((n,mat,bits) : Raw)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

local notation "A" => Fintype.card (Name Q Q n d₀)
local notation "nm" => NativeConcreteViewLabels.nameEquiv S.modulus n d₀
local notation "π" => NativeConcreteViewLaw.globalPerm S.modulus n

theorem canonical_length : (honestTable raw).length = A := by
  rw [honestTable_length,suffixCount_exact]
  have h := Fintype.card_congr (NativeConcreteViewLabels.rawNameEquiv S.modulus n d₀)
  simp only [Fintype.card_fin] at h
  exact h.symm

theorem rowVec_honestTable (hn : 0 < n) :
    rowVec A (honestTable raw) = ((D₀).honestTable (rowVec n bits)) ∘ (π).symm := by
  funext j
  obtain ⟨a,rfl⟩ := (nm).surjective j
  change _ = (D₀).honestTable (rowVec n bits) ((Fintype.equivFin _) ((nm).symm (nm a)))
  rw [Equiv.symm_apply_apply]
  exact honestTable_exact S mat bits hn a

theorem honestTable_canonical_legal (hn : 0 < n) (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (hx : rowVec n bits ∈ equations n mat) (q : Query Q (Pt Q (m₀+m₀)) d₀ n) :
    let V := NativeConcreteViewLaw.canonicalViews S.modulus n mat
      (fieldWidth_pos (kernelTarget n)) (exact_room S)
    restrict V q (rowVec A (honestTable raw)) ∈ V.legal q := by
  dsimp only
  rw [rowVec_honestTable S mat bits hn]
  exact NativeConcreteViewLaw.actualHonest S.modulus n mat
    (fieldWidth_pos (kernelTarget n)) (exact_room S) hmat μ _ hx q

end
end HaltingLCS.NativeKernelHonestTable

#print axioms HaltingLCS.NativeKernelHonestTable.rowVec_honestTable
#print axioms HaltingLCS.NativeKernelHonestTable.honestTable_canonical_legal
