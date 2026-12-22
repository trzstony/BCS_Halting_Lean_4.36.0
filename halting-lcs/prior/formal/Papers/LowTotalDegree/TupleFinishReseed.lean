module

public import Papers.LowTotalDegree.TupleCrossSeedComparison
public import Papers.LowTotalDegree.TupleFinalTransfer
import Mathlib.Tactic

/-! Close both private-seed replacements using the actual polynomial readouts and
the actual point and prediction comparisons. Only the fixed-true-seed decoded loss
and the extraction/prediction budgets remain inputs. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling
open scoped ComplexOrder

variable {F G A B U X Y ι κ : Type} [Field F] [Fintype F]
  [Fintype A] [Fintype B] [Fintype G] [Fintype U] [Finite X] [Finite Y]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Poly" => MvPolynomial (Fin m) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- A single answer component's actual measurements and its three comparison losses
for the private reseeding step. -/
structure ReseedComponent (X T : Type) (ρ : Density)
    (P : U → POVM G ι) (Q : U → POVM G κ) (e a : ℝ) where
  question : U → X
  polynomial : G → Poly
  degree : ∀ g, (polynomial g).totalDegree ≤ d
  decode : Poly → T
  bobPoint : U → Pt → POVM F κ
  prediction : X → Pt → POVM F ι
  bobProjective : ∀ u z, IsProjPOVM (bobPoint u z)
  predictionProjective : ∀ x z, IsProjPOVM (prediction x z)
  sameLoss : (avg univ (fun u => avg univ (fun z =>
    MixedBlock.prob ρ (P u) (Q u) (fun g h => eval z (polynomial g) ≠ eval z (polynomial h))))) ≤ e
  pointLoss : (avg univ (fun u => avg univ (fun z =>
    MixedBlock.prob ρ (P u) (bobPoint u z) (fun g b => eval z (polynomial g) ≠ b)))) ≤ e
  predictionLoss : (avg univ (fun u => avg univ (fun z =>
    MixedBlock.prob ρ (prediction (question u) z) (bobPoint u z) (· ≠ ·)))) ≤ a

variable {T : Type} [Fintype T]

open scoped Classical in
theorem ReseedComponent.crossLoss {ρ : Density} (hρ : ρ.PosSemidef) {e a : ℝ}
    (P : U → POVM G ι) (Q : U → POVM G κ)
    (S : ReseedComponent (F := F) (d := d) (m := m) X T ρ P Q e a)
    (hP : ∀ u, IsProjPOVM (P u)) (hQ : ∀ u, IsProjPOVM (Q u)) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hgap : (9 : ℝ) / 10 ≤ 1 - (d : ℝ) / Fintype.card F) :
    avg univ (fun u => avg (seedFiber S.question (S.question u)) (fun v => MixedBlock.prob ρ
      (mapOutcome (S.decode ∘ S.polynomial) (P v)) (mapOutcome (S.decode ∘ S.polynomial) (Q u))
        (· ≠ ·))) ≤ 9 * (e + a) := by
  classical
  simp only [BCSHalting.RecoveryDistance.prob_map hρ, Function.comp_apply]
  exact predecode_cross_seed_nine hρ S.question S.polynomial S.degree S.decode P Q
    S.bobPoint S.prediction hP hQ S.bobProjective S.predictionProjective he ha hgap
    S.sameLoss S.pointLoss S.predictionLoss

open scoped Classical in
/-- Private reseeding soundness for the actual decoded strategy, with no
cross-seed comparison or replacement-energy premises. -/
theorem finish_private_reseed {ρ : Density} (hρ : ρ.PosSemidef)
    (P : U → POVM G ι) (Q : U → POVM G κ) (hP : ∀ u, IsProjPOVM (P u))
    (hQ : ∀ u, IsProjPOVM (Q u)) (D₁ : POVM A ι) (D₂ : POVM B κ)
    (bad : U → A → B → Prop) {δ K r A' e γ a₁ a₂ : ℝ}
    (S₁ : ReseedComponent (F := F) (d := d) (m := m) X A ρ P Q e a₁)
    (S₂ : ReseedComponent (F := F) (d := d) (m := m) Y B ρ P Q e a₂)
    (hΓ : avg univ (fun u => MixedBlock.prob ρ
      (mapOutcome (S₁.decode ∘ S₁.polynomial) (P u))
      (mapOutcome (S₂.decode ∘ S₂.polynomial) (Q u)) (bad u)) ≤ γ)
    (hr : r ≤ δ) (hA' : A' ≤ 8 * δ) (he : e ≤ 16 * K * δ)
    (hgap : (9 : ℝ) / 10 ≤ 1 - (d : ℝ) / Fintype.card F)
    (he₀ : 0 ≤ e) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hn : 0 ≤ 30 * e + 3 * A')
    (ha : a₁ + a₂ ≤ A')
    (hγ : γ ≤ 2 * r + 3 * e + (30 * e + 3 * A') / (1 - (d : ℝ) / Fintype.card F)) :
    ∃ Alice : X → POVM A ι, ∃ Bob : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (Alice (S₁.question u)) (Bob (S₂.question u)) (bad u)) ≤
        (950 + 5200 * K) * δ := by
  classical
  let M₁ := fun u => mapOutcome (S₁.decode ∘ S₁.polynomial) (P u)
  let N₁ := fun u => mapOutcome (S₁.decode ∘ S₁.polynomial) (Q u)
  let M₂ := fun u => mapOutcome (S₂.decode ∘ S₂.polynomial) (P u)
  let N₂ := fun u => mapOutcome (S₂.decode ∘ S₂.polynomial) (Q u)
  have hM₁ (u : U) : IsProjPOVM (M₁ u) := mapOutcome_isProj _ _ (hP u)
  have hN₁ (u : U) : IsProjPOVM (N₁ u) := mapOutcome_isProj _ _ (hQ u)
  have hM₂ (u : U) : IsProjPOVM (M₂ u) := mapOutcome_isProj _ _ (hP u)
  have hN₂ (u : U) : IsProjPOVM (N₂ u) := mapOutcome_isProj _ _ (hQ u)
  have e₁ := (cross_seed_energy hρ S₁.question M₁ N₁ hM₁ hN₁).1
  have e₂ := (cross_seed_energy hρ S₂.question M₂ N₂ hM₂ hN₂).2
  have hs₁ := S₁.crossLoss hρ P Q hP hQ he₀ ha₁ hgap
  have hs₂ := S₂.crossLoss hρ P Q hP hQ he₀ ha₂ hgap
  exact private_answer_strategy hρ S₁.question S₂.question M₁ N₂ D₁ D₂ hM₁ hN₂ bad hΓ
    e₁ e₂ hr hA' he hgap hn hγ hs₁ hs₂ ha

end Papers.LowTotalDegree.Tuple
