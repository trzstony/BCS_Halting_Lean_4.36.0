import NativeMIPVerifierTable

set_option autoImplicit false
namespace HaltingLCS.NativeMIPFairGame
open NativeMIPVerifierCode

/-- The one-round two-prover polynomial-time class with thresholds 2/3 and
1/2, arbitrary private fair seeds, and finite tensor-product strategies.
Acceptance checks may depend on the hidden seed. -/
def MIPStarOneRound (P : Input → Prop) : Prop :=
  ∃ V : Verifier, ∀ x, (P x → (2 : ℝ)/3 ≤ value (data V x)) ∧
    (¬ P x → value (data V x) ≤ (1 : ℝ)/2)

/-- Perfect-completeness constant-gap version, with a rational separator
strictly exceeding the uniform soundness bound. -/
def MIPStarOneRoundConstantGap (P : Input → Prop) : Prop :=
  ∃ (V : Verifier) (p q : ℕ), 0 < q ∧ p < q ∧ ∀ x,
    (P x → ∃ s : S (data V x), score (data V x) s = 1) ∧
    (¬ P x → value (data V x) < (p : ℝ)/q)

end HaltingLCS.NativeMIPFairGame
