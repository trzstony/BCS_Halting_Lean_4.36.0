module

public import Papers.LowTotalDegree.TupleRejectionTransfer
public import Papers.LowTotalDegree.BCSHalting.RecoveryBlockMixture
public import Papers.LowTotalDegree.DiagonalSampling
import Mathlib.Tactic

/-! Remove the extra seed from a strategy by a separate local mixture for each
player. The operator-valued mixtures have exactly the independent conditional
sampling law, including the average perturbation bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd DiagonalSampling
open BCSHalting.RecoveryTripleDesign (uniformPOVM prob_uniformPOVM)
open scoped ComplexOrder Kronecker

variable {U X Y A B ι κ : Type}
  [Fintype U] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The conditional seed fiber that a player can sample from on its own question. -/
noncomputable def seedFiber (ask : U → X) (x : X) : Finset U := by
  classical
  exact univ.filter fun u => ask u = x

theorem seed_mem_fiber (ask : U → X) (u : U) : u ∈ seedFiber ask (ask u) := by
  classical
  simp [seedFiber]

/-- The mixture is local: it depends on the observed question only. Off the
support of the original verifier an arbitrary fixed measurement suffices. -/
noncomputable def privateSeedAlice (ask : U → X) (M : U → POVM A ι) (default : POVM A ι)
    (x : X) : POVM A ι :=
  if h : (seedFiber ask x).Nonempty then uniformPOVM _ h M else default

noncomputable def privateSeedBob (ask : U → Y) (N : U → POVM B κ) (default : POVM B κ)
    (y : Y) : POVM B κ :=
  if h : (seedFiber ask y).Nonempty then uniformPOVM _ h N else default

omit [Fintype U] in
private theorem prob_uniformPOVM_right (ρ : Density)
    (M : POVM A ι) (s : Finset U) (hs : s.Nonempty) (N : U → POVM B κ)
    (bad : A → B → Prop) :
    MixedBlock.prob ρ M (uniformPOVM s hs N) bad =
      avg s (fun u => MixedBlock.prob ρ M (N u) bad) := by
  classical
  let pr (N' : POVM B κ) (a : A) (b : B) : ℝ :=
    if bad a b then (((M.effect a ⊗ₖ N'.effect b) * ρ).trace).re else 0
  have hp (a : A) (b : B) : pr (uniformPOVM s hs N) a b =
      ∑ j ∈ s, (s.card : ℝ)⁻¹ * pr (N j) a b := by
    have hk : M.effect a ⊗ₖ (∑ j ∈ s, (N j).effect b) =
        ∑ j ∈ s, M.effect a ⊗ₖ (N j).effect b := by
      ext ⟨i, k⟩ ⟨l, q⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    by_cases h : bad a b
    · simp only [pr, h, ite_true, uniformPOVM, kronecker_smul, hk, smul_mul_assoc,
        sum_mul, trace_smul, trace_sum, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_sum]
    · simp [pr, h]
  change (∑ a, ∑ b, pr (uniformPOVM s hs N) a b) = _
  simp_rw [hp, sum_comm (s := (univ : Finset B)) (t := s)]
  rw [sum_comm]
  simp only [← mul_sum, avg, div_eq_mul_inv, mul_comm]
  rfl

/-- Both players privately resample independently from their own question fibers.
This matches the original verifier's outcome law on the same state. -/
theorem private_seed_joint (ρ : Density) (L₁ : U → X) (L₂ : U → Y)
    (M : U → POVM A ι) (N : U → POVM B κ) (D₁ : POVM A ι) (D₂ : POVM B κ)
    (u : U) (bad : A → B → Prop) :
    MixedBlock.prob ρ (privateSeedAlice L₁ M D₁ (L₁ u)) (privateSeedBob L₂ N D₂ (L₂ u)) bad =
      avg (seedFiber L₁ (L₁ u)) (fun u₁ =>
        avg (seedFiber L₂ (L₂ u)) (fun u₂ => MixedBlock.prob ρ (M u₁) (N u₂) bad)) := by
  have hL : (seedFiber L₁ (L₁ u)).Nonempty := ⟨u, seed_mem_fiber L₁ u⟩
  have hR : (seedFiber L₂ (L₂ u)).Nonempty := ⟨u, seed_mem_fiber L₂ u⟩
  simp only [privateSeedAlice, privateSeedBob, dite_eq_left hL, dite_eq_left hR]
  rw [prob_uniformPOVM]
  simp only [prob_uniformPOVM_right, avg, div_eq_mul_inv, mul_comm]

/-- The perturbation estimate holds after exact independent private resampling.
The displayed terms are the one-player replacement energies, averaged only over
the corresponding player's conditional fiber. -/
theorem private_seed_reject_bound {ρ : Density} (hρ : ρ.PosSemidef)
    (L₁ : U → X) (L₂ : U → Y)
    (M : U → POVM A ι) (N : U → POVM B κ) (D₁ : POVM A ι) (D₂ : POVM B κ)
    (hM : ∀ u, IsProjPOVM (M u)) (hN : ∀ u, IsProjPOVM (N u))
    (u : U) (bad : A → B → Prop) :
    MixedBlock.prob ρ (privateSeedAlice L₁ M D₁ (L₁ u)) (privateSeedBob L₂ N D₂ (L₂ u)) bad ≤
      3 * (MixedBlock.prob ρ (M u) (N u) bad +
        avg (seedFiber L₁ (L₁ u)) (fun u₁ =>
          ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M u₁)) +
        avg (seedFiber L₂ (L₂ u)) (fun u₂ =>
          ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N u₂))) := by
  rw [private_seed_joint]
  have hL : (seedFiber L₁ (L₁ u)).Nonempty := ⟨u, seed_mem_fiber L₁ u⟩
  have hR : (seedFiber L₂ (L₂ u)).Nonempty := ⟨u, seed_mem_fiber L₂ u⟩
  let f := fun u₁ => ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M u₁)
  let g := fun u₂ => ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N u₂)
  let e := MixedBlock.prob ρ (M u) (N u) bad
  have h1 (u₁ : U) (u₂ : U) : MixedBlock.prob ρ (M u₁) (N u₂) bad ≤ 3 * (e + f u₁ + g u₂) :=
    density_reject_transfer hρ _ _ _ _ (hM u) (hM u₁) (hN u) (hN u₂) bad
  have h := avg_mono (seedFiber L₁ (L₁ u)) fun u₁ _ =>
    avg_mono (seedFiber L₂ (L₂ u)) fun u₂ _ => h1 u₁ u₂
  rwa [show (fun u₁ => avg (seedFiber L₂ (L₂ u)) (fun u₂ => 3 * (e + f u₁ + g u₂))) =
      fun u₁ => 3 * (e + f u₁ + avg (seedFiber L₂ (L₂ u)) g) from
    funext fun _ => by rw [avg_scale, avg_add, avg_const hR], avg_scale, avg_add,
    avg_add, avg_const hL, avg_const hL] at h

end Papers.LowTotalDegree.Tuple
