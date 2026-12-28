import NativeRevisionConsequencesTraceGadgetSigned

/-! Package signedness of the actual compiled numeric reflection as a
single abstract lemma, before specializing to expensive local layouts.
The first lemma explicitly transports matrix ring structures across the
unique DecidableEq instance; the abstract proof used classical equality
while the actual numerical basis uses executable Fin equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeRevisionConsequencesTraceGadgetNumericSigned
open Matrix
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSpectral BaseSlofstraCompiler BaseSlofstraForward
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTraceGadgetSigned
noncomputable section

private theorem compiled_signed_any {N X V C : Type} [Fintype N] [dn : DecidableEq N]
    [DecidableEq V] [DecidableEq C] {D : Layout X V} (c : C → Conjugacy V)
    (A : Solution D (Matrix N N ℂ)) (h : ∀ k, (c k).Holds A.val)
    (hA : ∀ v, SignedPermutation (A.val v)) (v : FinalVar V C) :
    SignedPermutation (Matrix.of fun i j : Fin 2 × (Fin 2 × N) =>
      ((compiledSolution c A h).val v) i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2) := by
  have he : dn = Classical.decEq N := Subsingleton.elim _ _
  subst dn
  exact compiled_signed (N := N) (X := X) (V := V) (C := C) (D := D) c A h hA v

theorem compiled_numeric_signed {X V C : Type} {m : ℕ} [DecidableEq V] [DecidableEq C]
    {D : Layout X V} (c : C → Conjugacy V) (A : Solution D (M m))
    (h : ∀ k, (c k).Holds A.val) (hA : ∀ v, SignedPermutation (A.val v))
    (v : FinalVar V C) :
    SignedPermutation (flattenFour m ((compiledSolution c A h).val v)) := by
  have hc := compiled_signed_any (N := Fin m) (X := X) (V := V) (C := C) (D := D)
    c A h hA v
  exact flattenFour_signed (m := m) ((compiledSolution c A h).val v) hc
end
end HaltingLCS.NativeRevisionConsequencesTraceGadgetNumericSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceGadgetNumericSigned.compiled_numeric_signed
