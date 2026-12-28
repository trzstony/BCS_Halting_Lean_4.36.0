import NativeRevisionCompilerAssembly

/-! Compatibility spelling for the 0.9134 correctness predicate.
The actual revised compiler uses the identical predicate; no earlier
coefficient-emitter theorem is needed by the generic recognizer or
explicit-table specialization. -/
namespace HaltingLCS.NativeRevisionTighterRuntime

abbrev Correct9134 := NativeRevisionCompilerAssembly.CorrectOutput

end HaltingLCS.NativeRevisionTighterRuntime
