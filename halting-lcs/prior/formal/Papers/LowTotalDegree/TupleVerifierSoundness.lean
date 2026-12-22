module

public import Papers.LowTotalDegree.TupleVerifierMass
import Mathlib.Tactic

/-! Compose the actual verifier checks and private reseeding into a strategy
for the original two questions on the given state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open BCSHalting.RecoveryDistance (prob_nonneg)
open scoped ComplexOrder Kronecker

variable {F U X Y A B ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite X] [Finite Y]
  [Fintype A] [Fintype B] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Word" => (Pt → Sym)
local notation "Poly" => MvPolynomial (Fin h) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The circuit hypothesis as the exact projection of the Boolean satisfying
assignments, with separate encodings of the first two answers. -/
structure AnswerCircuit (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (accept : U → A → B → Prop) where
  encode₁ : A → (Fin (L.width 0) → Bool) → Bool
  encode₂ : B → (Fin (L.width 1) → Bool) → Bool
  injective₁ : Function.Injective encode₁
  injective₂ : Function.Injective encode₂
  extend : ∀ u a b, accept u a b →
    ∃ w : L.Arrays, L.satisfies (G u) w ∧ w 0 = encode₁ a ∧ w 1 = encode₂ b
  read : ∀ u (w : L.Arrays), L.satisfies (G u) w →
    ∃ a b, encode₁ a = w 0 ∧ encode₂ b = w 1 ∧ accept u a b

/-- The exact actual verifier soundness under its checked field hypotheses,
before removing projectivity by a common local dilation. All five prediction
losses are read from the submitted measurements. -/
theorem five_verifier_projective_soundness (hh : 1 ≤ h) (hd : 1 ≤ d)
    (hwide : 10 * d ≤ Fintype.card F) (hroot : 2 * (3 * s + 3 + 5 * d) ≤ Fintype.card F)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hc : EndToEnd.Classical (EndToEnd.code F h d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (L : FiveLayout (Fin h)) (hinj : ∀ i, Function.Injective (L.address i))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L G accept) (a₀ : A) (b₀ : B)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (N : U → Pt → POVM Sym κ)
    (hM : ∀ q, IsProjPOVM (M q)) (hN : ∀ u z, IsProjPOVM (N u z)) :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (L₁ u)) (N₀ (L₂ u)) (fun a b => ¬accept u a b)) ≤
        (950 + 5200 * BCSHalting.sharpBlockConstant (6 * R)) *
          fiveVerifierReject ρ L G L₁ L₂ M N := by
  classical
  let K := BCSHalting.sharpBlockConstant (6 * R)
  let δ := fiveVerifierReject ρ L G L₁ L₂ M N
  let ε := 16 * K * δ
  let r := verifierIdentityLoss ρ L G N
  let a := verifierPredictionLoss ρ L L₁ L₂ M N
  let α := ∑ i, a i
  let Δ := 1 - (d : ℝ) / Fintype.card F
  let γ := 2 * r + 3 * ε + (30 * ε + 3 * α) / Δ
  have hD0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hD : (9 : ℝ) / 10 ≤ Δ := by
    have h : (10 : ℝ) * d ≤ Fintype.card F := by exact_mod_cast hwide
    dsimp [Δ]
    have hi : (d : ℝ) / Fintype.card F ≤ 1 / 10 := (div_le_iff₀ hD0).mpr (by linarith)
    linarith
  have hqp : d < Fintype.card F := by omega
  obtain ⟨P, Q, hP, hQ, hPs, hQs, hp, hq'⟩ :=
    actual_verifier_extraction hh hq hR hc hρ hρ1 L G L₁ L₂ M N
  change _ ≤ ε at hp hq'
  have he0 : 0 ≤ ε := (avg_nonneg _ fun u _ => prob_nonneg hρ (P u) (Q u) _).trans hq'
  have ha0 (i : Fin 5) : 0 ≤ a i := by
    apply avg_nonneg _
    intro u _
    exact avg_nonneg _ fun z _ => prob_nonneg hρ _ _ _
  have hA0 : 0 ≤ α := sum_nonneg fun _ _ => ha0 _
  obtain ⟨hr, _, hA⟩ := fiveVerifier_actual_budgets hρ L G L₁ L₂ M N
  have hi := actual_identity_mass hρ L G P Q N hqp hd hroot hPs hp
  have ho := (actual_outside_mass hρ L hinj L₁ L₂ M P Q hqp hQs).trans
    (actual_five_prediction_chain hρ L L₁ L₂ M N P Q hp hq')
  have hOut :
      avg univ (fun u => MixedBlock.prob ρ (P u) (Q u) (fun _ w => badOutside L hqp w)) ≤
        (30 * ε + 3 * α) / Δ := by
    apply (le_div_iff₀ (show 0 < Δ by linarith)).mpr
    rw [mul_comm]
    exact ho
  let decode₁ (p : Poly) := decodeEncoded C.encode₁ a₀ (L.readArray 0 p)
  let decode₂ (p : Poly) := decodeEncoded C.encode₂ b₀ (L.readArray 1 p)
  have hg (u : U) (w : Word) (hi : ¬badIdentity L (G u) hqp w)
      (ho : ¬badOutside L hqp w) :
      accept u (decode₁ (componentCode hqp 0 w)) (decode₂ (componentCode hqp 1 w)) := by
    have hs (i : Fin 5) :
        ∃ p : MvPolynomial (Fin (L.width i)) F, componentCode hqp i w = rename (L.address i) p :=
      not_not.mp (fun hn => ho ⟨i, hn⟩)
    exact L.decoded_acceptance (G u) hinj C.encode₁ C.encode₂ C.injective₁ C.injective₂
      a₀ b₀ (accept u) (C.read u) (componentCode hqp · w) _
      (not_not.mp hi) hs
  have hDecode := avg_mono univ (fun u (_ : u ∈ (univ : Finset U)) =>
    decoded_rejection_le hρ (P u) (Q u) (decode₁ ∘ componentCode hqp 0)
      (decode₂ ∘ componentCode hqp 1) (fun a b => ¬accept u a b)
      (badIdentity L (G u) hqp) (badOutside L hqp)
      (fun w ha hb hn => hn (hg u w ha hb)))
  simp only [avg_add] at hDecode
  have hΓ :
      avg univ (fun u => MixedBlock.prob ρ
        (mapOutcome (decode₁ ∘ componentCode hqp 0) (P u))
        (mapOutcome (decode₂ ∘ componentCode hqp 1) (Q u)) (fun a b => ¬accept u a b)) ≤ γ := by
    change _ ≤ 2 * (r + ε) at hi
    dsimp only [γ]
    linarith only [hDecode, hq', hi, hOut]
  let S₁ := actual_reseed_component hρ hqp 0 P Q N hN L₁ (firstPrediction L M)
    (fun _ _ => mapOutcome_isProj _ _ (hM _)) decode₁ hPs hq' hp
    (le_of_eq (first_prediction_loss_eq ρ hρ L L₁ L₂ M N))
  let S₂ := actual_reseed_component hρ hqp 1 P Q N hN L₂ (secondPrediction L M)
    (fun _ _ => mapOutcome_isProj _ _ (hM _)) decode₂ hPs hq' hp
    (le_of_eq (second_prediction_loss_eq ρ hρ L L₁ L₂ M N))
  have h12 : a 0 + a 1 ≤ α := by
    unfold α
    have hs := sum_erase_add (univ.erase (0 : Fin 5)) a (by simp : 1 ∈ univ.erase (0 : Fin 5))
    have ht := sum_erase_add univ a (mem_univ (0 : Fin 5))
    have hu := sum_nonneg (s := (univ.erase (0 : Fin 5)).erase 1) (fun i _ => ha0 i)
    linarith
  exact finish_private_reseed hρ P Q hP hQ (POVM.const a₀) (POVM.const b₀)
    (fun u a b => ¬accept u a b) S₁ S₂ hΓ hr hA le_rfl hD he0 (ha0 0) (ha0 1)
    (by linarith only [he0, hA0]) h12 le_rfl

end Papers.LowTotalDegree.Tuple
