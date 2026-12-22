module

public import Papers.LowTotalDegree.TupleVerifierSoundness
public import Papers.LowTotalDegree.TupleVerifierPerfect
public import Papers.LowTotalDegree.TupleMixedAncillas
public import Papers.LowTotalDegree.TupleFieldChoice
import Mathlib.Tactic

/-! The answer-reduction strategy corollary for the canonical circuit wires,
field and five-prediction verifier. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open BCSHalting.VidickDilation
open scoped ComplexOrder

variable {F U X Y A B ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite X] [Finite Y]
  [Fintype A] [Fintype B] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

theorem five_verifier_soundness (hh : 1 ≤ h) (hd : 1 ≤ d)
    (hwide : 10 * d ≤ Fintype.card F) (hroot : 2 * (3 * s + 3 + 5 * d) ≤ Fintype.card F)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hc : EndToEnd.Classical (EndToEnd.code F h d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (L : FiveLayout (Fin h)) (hinj : ∀ i, Function.Injective (L.address i))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L G accept) (a₀ : A) (b₀ : B)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (N : U → Pt → POVM Sym κ) :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (L₁ u)) (N₀ (L₂ u)) (fun a b => ¬accept u a b)) ≤
        (950 + 5200 * BCSHalting.sharpBlockConstant (6 * R)) *
          fiveVerifierReject ρ L G L₁ L₂ M N := by
  classical
  let aStar : FiveAnswer F h d := .dummy
  let bStar : Sym := 0
  let U' := ancillaEmbed ι aStar
  let V' := ancillaEmbed κ bStar
  have hU : U'ᴴ * U' = 1 := ancillaEmbed_isometry aStar
  have hV : V'ᴴ * V' = 1 := ancillaEmbed_isometry bStar
  obtain ⟨P, hP, hPC⟩ := common_local_dilation aStar M
  obtain ⟨Q, hQ, hQC⟩ := common_local_dilation bStar (fun q : U × Pt => N q.1 q.2)
  have hρ' := attachDensity_pos hρ U' V'
  have hρ'₁ := (attachDensity_trace ρ U' V' hU hV).trans hρ1
  obtain ⟨M', N', hs⟩ := five_verifier_projective_soundness hh hd hwide hroot hq hR hc hρ' hρ'₁
    L hinj G L₁ L₂ accept C a₀ b₀ P (fun u z => Q (u, z)) hP (fun u z => hQ (u, z))
  have hv : fiveVerifierReject (attachDensity ρ U' V') L G L₁ L₂ P (fun u z => Q (u, z)) =
      fiveVerifierReject ρ L G L₁ L₂ M N := by
    unfold fiveVerifierReject fiveBranchReject
    have hPC' (q) : compressPOVM U' hU (P q) = M q := hPC q
    have hQC' (u : U) (z : Pt) : compressPOVM V' hV (Q (u, z)) = N u z := hQC (u, z)
    simp only [attachDensity_prob ρ U' V' hU hV, hPC', hQC']
  simp_rw [attachDensity_prob ρ U' V' hU hV, hv] at hs
  exact ⟨fun x => compressPOVM U' hU (M' x), fun y => compressPOVM V' hV (N' y), hs⟩

/-- The exact constant checked for the unconditional field family, using the
absolute scalar constant 100. -/
noncomputable def answerReductionConstant : ℝ :=
  950 + 5200 * BCSHalting.sharpBlockConstant (6 * 100)

variable {width : Fin 5 → ℕ}

local notation "Lw" => canonicalFiveLayout width s
local notation "hw" => wireCount width s
local notation "Fw" => verifierField (wireCount width s) s
local notation "dw" => 4 * wireCount width s
local notation "Pw" => (Fin (wireCount width s) → verifierField (wireCount width s) s)
local notation "Bw" => (AnswerIndex (wireCount width s) → verifierField (wireCount width s) s)
local notation "Aw" => FiveAnswer (verifierField (wireCount width s) s) (wireCount width s)
  (4 * wireCount width s)

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Same-state answer reduction for arbitrary finite-dimensional mixed
strategies, with the actual canonical question/answer format and field. -/
theorem answer_reduction_soundness [Fintype Fw] [DecidableEq Fw]
    (G : U → CircuitCheck (Fin hw) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit Lw G accept) (a₀ : A) (b₀ : B)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : FiveQuestion Lw U X Y Fw → POVM Aw ι) (N : U → Pw → POVM Bw κ) :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (L₁ u)) (N₀ (L₂ u))
          (fun a b => ¬accept u a b)) ≤
        answerReductionConstant * fiveVerifierReject ρ Lw G L₁ L₂ M N := by
  have hh : 1 ≤ hw := by
    unfold wireCount
    omega
  have hF := verifierField_bounds hw s
  exact five_verifier_soundness hh (by omega) (by omega) hF.2 (by omega) (R := 100)
    (by norm_num) (verifierField_classical hw s hh) hρ hρ1 Lw (canonical_address_injective width s)
    G L₁ L₂ accept C a₀ b₀ M N

omit [Field F] [Fintype F] [DecidableEq F] [Fintype U] [Finite X] [Finite Y] in
/-- Perfect completeness for the same canonical verifier; both local
projective strategy families keep the original shared vector. -/
theorem answer_reduction_completeness [Fintype Fw] [DecidableEq Fw]
    (G : U → CircuitCheck (Fin hw) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit Lw G accept)
    (widths_pos : ∀ i, 1 ≤ width i) (ψ : EuclideanSpace ℂ (ι × ι))
    (M₀ : X → POVM A ι) (N₀ : Y → POVM B ι)
    (hM₀ : ∀ x, IsProjPOVM (M₀ x)) (hN₀ : ∀ y, IsProjPOVM (N₀ y))
    (hC₁ : ∀ x a, CopyConsistent (coeff ψ) ((M₀ x).effect a))
    (hC₂ : ∀ y b, CopyConsistent (coeff ψ) ((N₀ y).effect b))
    (hComm : ∀ u a b, Commute ((M₀ (L₁ u)).effect a) ((N₀ (L₂ u)).effect b))
    (hPerfect : ∀ u a b, ¬accept u a b →
      ((M₀ (L₁ u)).kronecker (N₀ (L₂ u))).prob ψ (a, b) = 0) :
    ∃ (M : FiveQuestion Lw U X Y Fw → POVM Aw ι) (N : U → Pw → POVM Bw ι),
      (∀ q, IsProjPOVM (M q)) ∧ (∀ u z, IsProjPOVM (N u z)) ∧
      (∀ u z v t a b,
        let q := fiveAliceQuestion Lw L₁ L₂ u z v t
        CopyConsistent (coeff ψ) ((M q).effect a) ∧
        CopyConsistent (coeff ψ) ((N u z).effect b) ∧
        Commute ((M q).effect a) ((N u z).effect b)) ∧
      ∀ u z v t, pr ψ (M (fiveAliceQuestion Lw L₁ L₂ u z v t)) (N u z)
        (fun a b => ¬fiveAccept Lw G u z v t a b) = 0 := by
  apply five_verifier_perfect_completeness ψ Lw G L₁ L₂ M₀ N₀ hM₀ hN₀ hC₁ hC₂ hComm
    accept hPerfect C.encode₁ C.encode₂ C.extend widths_pos
  change 3 * s + 1 + ∑ i, width i ≤ 4 * wireCount width s
  unfold wireCount
  omega

end Papers.LowTotalDegree.Tuple
