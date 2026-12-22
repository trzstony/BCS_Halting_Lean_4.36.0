import GadgetCompactNames

set_option autoImplicit false
namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeEmitterPrimitives HaltingLCS.NativeRowEmitter HaltingLCS.NativeRowSyntax

def compileCompactBase (L : ℕ) (x : SignedInput) :=
  uniformizeCapped (compactRows (compileSignedDirect L x))

theorem compileCompactBase_polytime (L : ℕ) :
    ComputableInPolyTime (compileCompactBase L) encSignedInput (encList rowEncoding) :=
  (uniformizeCapped_polytime rowEncoding).comp
    (compactRows_polytime.comp (compileSignedDirect_polytime L))

open HaltingLCS.ExplicitCompiler in
theorem compileCompactBase_exact (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hv : ∀ y ∈ x.1, ValidMass y.2) :
    baseArray (compileCompactBase L x) =
      (uniformize (originalWeightedRows (compactRows (compileSigned L x)))).toArray := by
  unfold compileCompactBase
  rw [compileSignedDirect_eq]
  rw [uniformizeCapped_eq _ (compactRows_valid _ (compileSigned_valid L x h hs hv))]
  simp [baseArray, uniformize, originalWeightedRows, List.map_flatMap, List.flatMap_map,
    List.map_replicate]

end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.compileCompactBase_polytime

#print axioms HaltingLCS.NativeLocalTemplates.compileCompactBase_exact
