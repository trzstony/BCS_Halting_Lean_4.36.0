import PairCoefficientSpace
import ActualOccurrenceLaw

set_option autoImplicit false

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open HaltingLCS.DetectingSupport

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

theorem root_mem_labels (q : Root r hr) (s : ActualSeed T r hr)
    (a : BinaryAlgebra (TilingGenerator T.length)) (inv : Bool)
    (ha : (.root q.val.1 q.val.2 q.property a, inv) ∈ wordFor T r hr s) :
    a ∈ pairLabels r hr (T := T) mark q := by
  apply occurrence_mem_labels T r hr mark q s (a, inv)
  apply List.mem_filterMap.mpr
  exact ⟨(.root q.val.1 q.val.2 q.property a, inv), ha, by simp [projectLetter]⟩

theorem marker_mem_labels (q : Root r hr) (hq : q.val = (i0 r hr, .inr (.inr ()))) :
    (literalMarker mark).val ∈ pairLabels r hr (T := T) mark q := by
  classical
  apply Finset.mem_union_right
  simp [adjoinedCoeffs, hq]

def registryRoot (q : Root r hr) (a : Label T r hr mark q) : Name r hr
    (BinaryAlgebra (TilingGenerator T.length)) :=
  .root q.val.1 q.val.2 q.property a.val

theorem registryRoot_injective : Function.Injective
    (fun p : Σ q : Root r hr, Label T r hr mark q => registryRoot T r hr mark p.1 p.2) := by
  intro ⟨q,a⟩ ⟨p,b⟩ h
  have hqp : q = p := by
    apply Subtype.ext
    injection h with h₁ h₂ h₃
    exact Prod.ext h₁ h₂
  subst p
  exact congrArg (Sigma.mk q) (Subtype.ext (by injection h))

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.root_mem_labels
#print axioms HaltingLCS.LiteralTests.marker_mem_labels
#print axioms HaltingLCS.LiteralTests.registryRoot_injective
