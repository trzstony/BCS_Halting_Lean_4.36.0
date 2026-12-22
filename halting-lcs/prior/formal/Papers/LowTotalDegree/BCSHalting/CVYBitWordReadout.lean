module

public import Papers.LowTotalDegree.BCSHalting.CVYBitLineAdapter
import Mathlib.Tactic

/-! Reading polynomial labels from the projective codeword measurements
returned by Theorem 1 in the CVY bit decoder. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

theorem cvyWord_exists (w : Point F m → F) (hw : w ∈ EndToEnd.code F m d) :
    ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = w x := by
  classical
  rw [EndToEnd.code, mem_filter] at hw
  obtain ⟨p, hp, he⟩ := hw.2
  exact ⟨p, hp, fun x => (he x).symm⟩

/-- Choose a bounded-degree polynomial on the entire finite output type.
Unsupported invalid words receive a harmless zero representative. -/
noncomputable def cvyWordPolynomial (d : ℕ) (w : Point F m → F) : MvPolynomial (Fin m) F :=
  if h : w ∈ EndToEnd.code F m d then (cvyWord_exists w h).choose else 0

theorem cvyWordPolynomial_degree (d : ℕ) (w : Point F m → F) :
    (cvyWordPolynomial d w).totalDegree ≤ d := by
  unfold cvyWordPolynomial
  split
  · next h => exact (cvyWord_exists w h).choose_spec.1
  · exact (MvPolynomial.totalDegree_zero).le.trans (Nat.zero_le _)

theorem cvyWordPolynomial_eval {w : Point F m → F} (hw : w ∈ EndToEnd.code F m d) (x : Point F m) :
    MvPolynomial.eval x (cvyWordPolynomial d w) = w x := by
  rw [cvyWordPolynomial, dite_eq_left hw]
  exact (cvyWord_exists w hw).choose_spec.2 x

/-- On a supported codeword the whole-line event is exactly polynomial
inequality, thanks to the bounded degree and fixed line coordinate. -/
theorem cvyLineWord_ne_iff (hq : d < Fintype.card F) (l : LocalVerifierSampler.Line F m)
    (p : Polynomial F) (hp : p.natDegree ≤ d) {w : Point F m → F}
    (hw : w ∈ EndToEnd.code F m d) :
    (∃ x ∈ l.val, lineAnswerWord l p x ≠ w x) ↔
      p ≠ restrictLine (cvyWordPolynomial d w) (LocalVerifierSampler.base l)
        (LocalVerifierSampler.direction l) := by
  let r := restrictLine (cvyWordPolynomial d w) (LocalVerifierSampler.base l)
    (LocalVerifierSampler.direction l)
  have hr : r.natDegree ≤ d :=
    (natDegree_restrictLine_le _ _ _).trans (cvyWordPolynomial_degree d w)
  have heval (t : F) : r.eval t = w (LocalVerifierSampler.point l t) :=
    (eval_restrictLine _ _ _ _).trans (cvyWordPolynomial_eval hw _)
  change _ ↔ p ≠ r
  constructor
  · rintro ⟨x, hx, hn⟩ he
    obtain ⟨t, ht⟩ := (bitLineParameterEquiv l).surjective ⟨x, hx⟩
    have xx : LocalVerifierSampler.point l t = x := congrArg Subtype.val ht
    apply hn
    rw [← xx, lineAnswerWord_at, he, heval]
  · intro hn
    by_contra! hall
    apply hn
    apply (RevisedTensor.line_labels_eq_iff hq hp hr).mpr
    intro t
    rw [heval, ← lineAnswerWord_at l p t]
    exact hall _ (LocalVerifierSampler.point_mem l t)

variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B]
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Events that coincide where both effects are nonzero have exactly the
same joint probability. -/
theorem cvy_prob_congr_supported (ρ : Density) (M : POVM A ι) (N : POVM B κ)
    (bad₀ bad₁ : A → B → Prop)
    (he : ∀ a b, M.effect a ≠ 0 → N.effect b ≠ 0 → (bad₀ a b ↔ bad₁ a b)) :
    prob ρ M N bad₀ = prob ρ M N bad₁ := by
  classical
  unfold prob
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hm : M.effect a = 0
  · simp [hm]
  · by_cases hn : N.effect b = 0
    · simp [hn]
    · simp only [he a b hm hn]

/-- Original left/right outcome types and fitted polynomial labels can be
mixed; the whole-line loss is exactly the disagreement of two polynomials. -/
theorem cvyLineWord_prob_eq {ρ : Density} (hρ : ρ.PosSemidef) (hq : d < Fintype.card F)
    (l : LocalVerifierSampler.Line F m) (M : POVM A ι) (Q : POVM (Point F m → F) κ)
    (p : A → Polynomial F) (hp : ∀ a, (p a).natDegree ≤ d)
    (hQ : ∀ w ∉ EndToEnd.code F m d, Q.effect w = 0) :
    prob ρ (mapOutcome (fun a => lineAnswerWord l (p a)) M) Q
        (fun g w => ∃ x ∈ l.val, g x ≠ w x) =
      prob ρ M Q (fun a w => p a ≠
        restrictLine (cvyWordPolynomial d w) (LocalVerifierSampler.base l)
          (LocalVerifierSampler.direction l)) := by
  have hmap := RecoveryDistance.prob_map hρ M Q (fun a => lineAnswerWord l (p a)) id
    (fun g w => ∃ x ∈ l.val, g x ≠ w x)
  rw [mapOutcome_id] at hmap
  rw [hmap]
  apply cvy_prob_congr_supported
  intro a w _ hw
  have hmem : w ∈ EndToEnd.code F m d := by
    by_contra hn
    exact hw (hQ _ hn)
  exact cvyLineWord_ne_iff hq l (p a) (hp a) hmem

end Papers.LowTotalDegree.BCSHalting.CVY
