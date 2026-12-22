import NativeNestedDenseModel

/-! The local input tape uses the emitted width, whereas the analytic
model uses the certified view width. Casting coordinates across their
equality preserves the uniform distance and the designated names. -/
set_option autoImplicit false
namespace HaltingLCS.NativeKernelCoordinateCast

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView

noncomputable section

def toWidth {a b : ℕ} (h : a = b) : Word a →ₗ[Bit] Word b :=
  LinearMap.pi (fun j : Fin b => LinearMap.proj (Fin.cast h.symm j))

@[simp] theorem toWidth_rfl {a : ℕ} : toWidth (rfl : a = a) = LinearMap.id := by
  ext x j
  rfl

theorem uniform_inputDistance {a b : ℕ} (h : a = b)
    [Nonempty (Fin a)] [Nonempty (Fin b)] (C : Submodule Bit (Word b)) (x : Word a) :
    inputDistance (C.comap (toWidth h)) (bitUniform (Fin a)) x =
    inputDistance C (bitUniform (Fin b)) (toWidth h x) := by
  subst b
  simp only [toWidth_rfl,Submodule.comap_id,LinearMap.id_apply]

end
end HaltingLCS.NativeKernelCoordinateCast

#print axioms HaltingLCS.NativeKernelCoordinateCast.uniform_inputDistance
