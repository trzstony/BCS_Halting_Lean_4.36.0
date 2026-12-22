module

public import Papers.LowTotalDegree.BCSHalting.RecoveryAffineWords
public import Papers.LowTotalDegree.BCSHalting.RecoveryFinal
import Mathlib.Tactic

/-! Push the original-space projective degree-one codeword POVMs through
the canonical affine coefficient map. The one-bit prediction event is
unchanged; word disagreement can only decrease. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryAffineDecoder

open Matrix Finset Cslib.Quantum StrategyMatrix
open RecoveryComparison RecoveryDistance RecoveryReadout RecoveryAffineWords
open RecoveryFinal ThreeVariableVerifierCore
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

abbrev Word (F : Type) (n : ℕ) := (Fin n → F) → F

/-- The one-bit theorem's local conclusion restricted to a question's own
point names and to the nonzero trace indices in the actual test. -/
structure WordLocal (ρ : Density) {n : ℕ}
    (Bob : (Fin n → F) → TraceIndex F → POVM Bool κ) (Kδ : ℝ) where
  alice : POVM (Word F n) ι
  bob : POVM (Word F n) κ
  alice_projective : EndToEnd.IsProjPOVM alice
  bob_projective : EndToEnd.IsProjPOVM bob
  alice_support : ∀ w ∉ EndToEnd.code F n 1, alice.effect w = 0
  bob_support : ∀ w ∉ EndToEnd.code F n 1, bob.effect w = 0
  agree : prob ρ alice bob (· ≠ ·) ≤ Kδ
  predicts : (𝔼 r : TraceIndex F, 𝔼 p : Fin n → F,
    disagree ρ alice (Bob p r) (fun w => traceBit r.val (w p)) id) ≤ Kδ

open scoped Classical in
theorem event_eq_of_left_support {A B : Type} [Fintype A] [Fintype B]
    {ρ : Density} (M : POVM A ι) (N : POVM B κ) (S : Finset A)
    (hs : ∀ a ∉ S, M.effect a = 0) (f g : A → B → Prop)
    (h : ∀ a ∈ S, ∀ b, f a b ↔ g a b) :
    prob ρ M N f = prob ρ M N g := by
  unfold prob
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ S
  · rw [propext (h a ha b)]
  · rw [hs a ha]
    simp only [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, ite_self]

theorem readout_agree {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM A κ) (f : A → B) :
    prob ρ (mapOutcome f M) (mapOutcome f N) (· ≠ ·) ≤ prob ρ M N (· ≠ ·) := by
  rw [prob_map hρ]
  exact prob_mono hρ M N fun a b hab h => hab (congrArg f h)

/-- Relabeling a projective word measurement by its right coefficient data
keeps the probability of each test against Bob's original bit measurement. -/
theorem right_prediction_eq {ρ : Density} (hρ : ρ.PosSemidef) {n : ℕ}
    (M : POVM (Word F n) ι) (N : POVM Bool κ)
    (hs : ∀ w ∉ EndToEnd.code F n 1, M.effect w = 0) (r : F) (p : Fin n → F) :
    disagree ρ (mapOutcome readRight M) N (right_trace r p) id =
      disagree ρ M N (fun w => traceBit r (w p)) id := by
  rw [disagree, disagree, ← mapOutcome_id N, prob_map hρ]
  simp only [mapOutcome_id, id_eq]
  apply event_eq_of_left_support M N (EndToEnd.code F n 1) hs
  intro w hw b
  rw [readRight_eval hw p]
  rfl

/-- The analogous original-bit probability identity for the left codeword,
separating its spare coordinate. -/
theorem left_prediction_eq {ρ : Density} (hρ : ρ.PosSemidef) {n : ℕ}
    (M : POVM (Word F (n + 1)) ι) (N : POVM Bool κ)
    (hs : ∀ w ∉ EndToEnd.code F (n + 1) 1, M.effect w = 0) (r t : F) (h : Fin n → F) :
    disagree ρ (mapOutcome readLeft M) N (left_trace r h t) id =
      disagree ρ M N (fun w => traceBit r (w (Fin.snoc h t))) id := by
  rw [disagree, disagree, ← mapOutcome_id N, prob_map hρ]
  simp only [mapOutcome_id, id_eq]
  apply event_eq_of_left_support M N (EndToEnd.code F (n + 1) 1) hs
  intro w hw b
  rw [readLeft_eval hw h t]
  rfl

omit [Field F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem uniform_snoc {n : ℕ} (f : (Fin (n + 1) → F) → ℝ) :
    (𝔼 t : F, 𝔼 h : Fin n → F, f (Fin.snoc h t)) = 𝔼 p, f p := by
  rw [← RecoveryMaskMarginals.expect_product (fun p : F × (Fin n → F) => f (Fin.snoc p.2 p.1))]
  exact Fintype.expect_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => F)) _ _ fun _ => rfl

variable {X Y : Type} [Fintype X] [Fintype Y] {k : ℕ}

/-- Upgrade the per-x degree-one word decoders to the exact coefficient
interface consumed by the same-state recovery theorem. -/
noncomputable def leftLocal_of_words {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k) (N : Variable (F := F) D → POVM Bool κ)
    (δ : X → ℝ) (K : ℝ)
    (W : ∀ x, WordLocal (ι := ι) ρ
      (fun (p : Fin (D.width x + 1) → F) r => N (left D x (Fin.init p) (p (Fin.last _)) r))
      (K * δ x)) : LeftLocal ρ D N δ K where
  alice x := mapOutcome readLeft (W x).alice
  bob x := mapOutcome readLeft (W x).bob
  alice_projective x := mapOutcome_isProj _ _ (W x).alice_projective
  bob_projective x := mapOutcome_isProj _ _ (W x).bob_projective
  agree x := (readout_agree hρ _ _ readLeft).trans (W x).agree
  predicts x := by
    let hh (r : TraceIndex F) (p : Fin (D.width x + 1) → F) :=
      disagree ρ (W x).alice (N (left D x (Fin.init p) (p (Fin.last _)) r))
        (fun w => traceBit r.val (w p)) id
    have he (r : TraceIndex F) (t : F) (h : Fin (D.width x) → F) :
        disagree ρ (mapOutcome readLeft (W x).alice) (N (left D x h t r))
          (left_trace r.val h t) id = hh r (Fin.snoc h t) := by
      simp only [hh, Fin.init_snoc, Fin.snoc_last]
      exact left_prediction_eq hρ _ _ (W x).alice_support _ _ _
    simp only [he, uniform_snoc (hh _)]
    exact (W x).predicts

/-- Upgrade the per-y degree-one word decoders analogously. -/
noncomputable def rightLocal_of_words {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k) (N : Variable (F := F) D → POVM Bool κ)
    (δ : Y → ℝ) (K : ℝ)
    (W : ∀ y, WordLocal (ι := ι) ρ (fun p r => N (right D y p r)) (K * δ y)) :
    RightLocal ρ D N δ K where
  alice y := mapOutcome readRight (W y).alice
  bob y := mapOutcome readRight (W y).bob
  alice_projective y := mapOutcome_isProj _ _ (W y).alice_projective
  bob_projective y := mapOutcome_isProj _ _ (W y).bob_projective
  agree y := (readout_agree hρ _ _ readRight).trans (W y).agree
  predicts y := by
    simp only [right_prediction_eq hρ _ _ (W y).alice_support]
    exact (W y).predicts

end Papers.LowTotalDegree.BCSHalting.RecoveryAffineDecoder
