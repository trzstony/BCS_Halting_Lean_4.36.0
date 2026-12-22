import NativeCorollaryMIPWireSemantics

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRowSyntax NativeRowEmitter
open NativeCorollaryVerifierCode NativeMIPVerifierCode NativeMIPFairGame
open NativeCorollarySampler ConcreteBaseLayout
open scoped BigOperators

noncomputable section
variable (V : Verifier) (w : Input) (rs : Table)
variable (hseed : V.seedBits w = seedBits rs)
variable (B : ℕ) (fit : Fits (rowsOf rs) B) (sorted : Sorted (rowsOf rs))
variable [Nonempty (Fin (rowsOf rs).size)]

private theorem indicator_irrel {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    (h : p ↔ q) :
    @ite ℝ p dp 1 0 = @ite ℝ q dq 1 0 :=
  @ite_cond_congr ℝ p q dp dq 1 0 (propext h)

/-- Finite seed transport for the actual on-wire fair sampler; the classical
and executable equality deciders do not have to be definitionally equal. -/
theorem weight_on_wire_bridge (x : Fin (rowsOf rs).size) (y : Fin B) :
    (short rs B fit sorted).questionWeight x y =
      (∑ i : Fin (seedCount V w),
        if (chosen V w rs hseed B fit sorted i).1 = x ∧
           (chosen V w rs hseed B fit sorted i).2 = y then (1 : ℝ) else 0) /
      seedCount V w := by
  classical
  change NativeCorollarySampler.weight (layoutOf rs B fit sorted)
    (widthOf rs B fit sorted) (enumerator rs) x y = _
  unfold NativeCorollarySampler.weight
  have hd : (seedCount V w : ℝ) =
      (2 ^ Nat.clog 2 (NativeCorollarySampler.count (X := Fin (rowsOf rs).size)) : ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℝ)) (seeds_eq V w rs hseed)
  rw [hd]
  congr 1
  symm
  let e : Fin (seedCount V w) ≃ NativeCorollarySampler.seeds (X := Fin (rowsOf rs).size) :=
    finCongr (seeds_eq V w rs hseed)
  apply Fintype.sum_equiv e
  intro i
  apply indicator_irrel
  change (sampledPair rs B fit sorted (e i)).1 = x ∧
      (sampledPair rs B fit sorted (e i)).2 = y ↔
    sampledPair rs B fit sorted (e i) = (x,y)
  exact ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

end
end HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

#print axioms HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.weight_on_wire_bridge
