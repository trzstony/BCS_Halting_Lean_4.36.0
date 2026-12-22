module

public import Papers.LowTotalDegree.BlockAssembly
public import Papers.LowTotalDegree.ExtendedBlockSoundness
import Mathlib.Tactic

/-! An Alice-side purification transfers the word POVM to the original Bob space. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedPurification

open Matrix Finset Cslib.PCP Cslib.Quantum StrategyMatrix _root_.Papers.LowTotalDegree.Dilation
open EndToEnd FilterIteration
open scoped ComplexOrder Kronecker

section State

variable {ι κ e A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype e] [DecidableEq e] [Fintype A] [Fintype B]

/-- The purification coefficients, putting the environment on Alice's side. -/
def stack (Z : e → Matrix ι κ ℂ) : Matrix (ι × e) κ ℂ :=
  Matrix.of fun a b => Z a.2 a.1 b

/-- Attach an unused environment to a measurement. -/
noncomputable def lift (M : POVM A ι) : POVM A (ι × e) where
  effect a := M.effect a ⊗ₖ (1 : Matrix e e ℂ)
  posSemidef a := (M.posSemidef a).kronecker (Matrix.PosSemidef.one)
  sum_effect := by
    have he : (∑ a, M.effect a ⊗ₖ (1 : Matrix e e ℂ)) =
        (∑ a, M.effect a) ⊗ₖ (1 : Matrix e e ℂ) := by
      ext ⟨i,k⟩ ⟨j,l⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]
    rw [he, M.sum_effect, one_kronecker_one]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem lift_mul_stack (M : Matrix ι ι ℂ) (Z : e → Matrix ι κ ℂ) :
    (M ⊗ₖ (1 : Matrix e e ℂ)) * stack Z = stack (fun i => M * Z i) := by
  ext ⟨a, i⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stack, of_apply, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

omit [Fintype ι] [Fintype e] [DecidableEq ι] [DecidableEq κ] [DecidableEq e] in
theorem stack_mul (Z : e → Matrix ι κ ℂ) (N : Matrix κ κ ℂ) :
    stack Z * N = stack (fun i => Z i * N) := rfl

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq e] in
theorem stack_pair (Z W : e → Matrix ι κ ℂ) :
    (stack Z)ᴴ * stack W = ∑ i, (Z i)ᴴ * W i := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, stack, of_apply,
    Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq e] in
theorem stack_norm (Z : e → Matrix ι κ ℂ) (hn : ∑ i, ((Z i)ᴴ * Z i).trace = 1) :
    ‖hs (stack Z)‖ = 1 := by
  have h := hs_norm_sq (stack Z)
  rw [stack_pair, trace_sum, hn, Complex.one_re] at h
  nlinarith [norm_nonneg (hs (stack Z))]

/-- Every joint event in the purification has its original mixed probability. -/
theorem pr_stack (Z : e → Matrix ι κ ℂ) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) :
    pr (hs (stack Z)) (lift (e := e) M) N bad = ∑ i, pr (hs (Z i)) M N bad := by
  classical
  simp only [pr_trace, coeff_hs, lift, lift_mul_stack, stack_mul, stack_pair, trace_sum,
    Complex.re_sum]
  rw [Finset.sum_comm (f := fun i a => ∑ b, if bad a b then
    ((Z i)ᴴ * (M.effect a * Z i * (N.effect b)ᵀ)).trace.re else 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : bad a b <;> simp [h]

end State

section Block

variable {X Sig ι κ e : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype e] [DecidableEq e]

/-- Symbol loss evaluated in the ensemble without adding an environment to either input. -/
noncomputable def blockLoss (μ : Finset X → ℝ) (Z : e → Matrix ι κ ℂ)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j *
    ∑ i, pr (hs (Z i)) (Alice j.1) (Bob j.2) (fun g a => g j.2 ≠ a)

omit [DecidableEq e] in
/-- The original-space Bob predictor for a normalized mixed state. -/
theorem predictor {code : Finset (X → Sig)} {allowed : Finset X → (X → Sig) → Prop}
    {μ : Finset X → ℝ} {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (game : TwoProverGame (Finset X) X (X → Sig) Sig) (hGame : IsBlockGame μ game)
    (Z : e → Matrix ι κ ℂ) (hn : ∑ i, ((Z i)ᴴ * Z i).trace = 1)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ∃ Q : POVM {p // p ∈ code} κ,
      (∑ j : Finset X × X, queryWeight μ j *
        ∑ i, pr (hs (Z i)) (Alice j.1) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤
        boostConstant R * blockLoss μ Z Alice Bob := by
  classical
  let St : QuantumStrategy (Finset X) X (X → Sig) Sig (ι × e) κ :=
    ⟨hs (stack Z), stack_norm Z hn, fun b => lift (Alice b), Bob⟩
  have hSt : ExtendedBlock.Legal allowed μ St := by
    intro b hb g hg
    change (Alice b).effect g ⊗ₖ (1 : Matrix e e ℂ) = 0
    rw [hLegal b hb g hg, Matrix.zero_kronecker]
  have hδ : 1 - game.quantumWinProb St = blockLoss μ Z Alice Bob := by
    rw [block_loss_eq h.pair hGame St]
    unfold blockLoss
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
    change (μ b * (if x ∈ b then (1 : ℝ) else 0) / ↑b.card) *
      pr (hs (stack Z)) (lift (e := e) (Alice b)) (Bob x) (fun g a => g x ≠ a) = _
    rw [pr_stack]
    simp only [queryWeight, mul_div_assoc]
  obtain ⟨Q, hQ⟩ := ExtendedBlock.predictor h game hGame St hSt
  refine ⟨Q, ?_⟩
  rw [hδ] at hQ
  change (∑ j : Finset X × X, queryWeight μ j *
    pr (hs (stack Z)) (lift (e := e) (Alice j.1)) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤ _ at hQ
  simpa only [pr_stack] using hQ

end Block

end Papers.LowTotalDegree.MixedPurification
