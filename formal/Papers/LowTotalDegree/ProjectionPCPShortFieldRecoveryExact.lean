module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery
import Mathlib.Tactic

/-! The measured rejection of the postprocessed state is the exact
private-draw mean of the pushed-back rejection events. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery

open Matrix Cslib.Quantum
open BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldBitDraw
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

theorem recovered_prob (r : Draw F m ℓ s) (bad : Answer F s → F → Prop) :
    MixedBlock.prob S.state ((recovered basis S D).alice (questions C r).1)
      ((recovered basis S D).bob (questions C r).2) bad =
      MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r)) (fun x y =>
        bad (aliceAnswer basis (questions C r).1 (ProjectionPCPShortWordReadout.read x))
          (bobAnswer basis (questions C r).2 (ProjectionPCPShortWordReadout.read y))) :=
  prob_map S.positive (D.P (left C r)) (D.Q (right C r))
    (fun x => aliceAnswer basis (questions C r).1 (ProjectionPCPShortWordReadout.read x))
    (fun y => bobAnswer basis (questions C r).2 (ProjectionPCPShortWordReadout.read y)) bad

private def drawLoss (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool) (r : Draw F m ℓ s) : ℝ :=
  MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r))
    (fun a b => decodedAccept basis C read sign r a b = false)

theorem field_loss_exact (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool) :
    ProjectionPCPFieldRecovery.fieldLoss C (recovered basis S D) read sign =
      average C (fun r => MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r))
        (fun a b => decodedAccept basis C read sign r a b = false)) := by
  have h₁ : ProjectionPCPFirstLineDecode.rawLineReject C (recovered basis S D) =
      fun j l t => drawLoss basis C S D read sign (.line j l t) := by
    funext j l t
    exact recovered_prob basis C S D (.line j l t) (fun a b => lineAccept a t b = false)
  have h₂ : ProjectionPCPFirstCurveChain.innerReject C (recovered basis S D) read sign =
      fun j t w u => drawLoss basis C S D read sign (.inner j t w u) := by
    funext j t w u
    exact recovered_prob basis C S D (.inner j t w u)
      (fun a b => innerAccept C read sign j a u b = false)
  have h₃ : ProjectionPCPOuterPointChain.outerReject C (recovered basis S D) read sign =
      fun j t w => drawLoss basis C S D read sign (.outer j t w) := by
    funext j t w
    exact recovered_prob basis C S D (.outer j t w)
      (fun a b => outerAccept C read sign j a b = false)
  unfold ProjectionPCPFieldRecovery.fieldLoss
  rw [h₁, h₂, h₃]
  rfl

end Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery
