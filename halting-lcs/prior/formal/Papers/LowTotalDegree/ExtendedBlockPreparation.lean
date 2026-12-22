module

public import Papers.LowTotalDegree.StrategyDilation
public import Papers.LowTotalDegree.ResidualBoost
import Mathlib.Tactic

/-! Positive square, projective data used in the operator analysis of the block game.
The isometries remember the original spaces for the final rounding. -/

@[expose] public section

namespace Papers.LowTotalDegree.ExtendedBlock

open Matrix Finset Cslib.PCP Cslib.Quantum StrategyMatrix Comparison EndToEnd
open _root_.Papers.LowTotalDegree.Filter FilterIteration ResidualBoost
open scoped ComplexOrder

variable {X Sig ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The classical decoder permits any locally accepted answers, including those that do
not extend to a global codeword. -/
def LocalClassical (code : Finset (X → Sig)) (allowed : Finset X → (X → Sig) → Prop)
    (μ : Finset X → ℝ) (R : ℝ) : Prop :=
  ∀ g : Finset X → X → Sig, (∀ S, μ S ≠ 0 → allowed S (g S)) → ∀ f : X → Sig,
    ∃ p ∈ code, ((univ.filter fun x => p x ≠ f x).card : ℝ) / Fintype.card X ≤
      R * ∑ S, μ S * (((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card)

/-- Local-answer hypothesis of revised tensor-stability, Section 2. An accepted local answer
is represented by a total function, with coordinates outside its block unused. -/
structure Hyp (code : Finset (X → Sig)) (allowed : Finset X → (X → Sig) → Prop)
    (μ : Finset X → ℝ) (χ R : ℝ) : Prop where
  pair : IsPairLaw μ
  nonempty : code.Nonempty
  containsCode : ∀ S, μ S ≠ 0 → ∀ p ∈ code, allowed S p
  chi_nonneg : 0 ≤ χ
  chi_le : χ ≤ 1 / 2
  agree : ∀ S, μ S ≠ 0 → ∀ g g', allowed S g → allowed S g' →
    (∃ x ∈ S, g x ≠ g' x) →
      ((S.filter fun x => g x = g' x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)
  one_le_R : 1 ≤ R
  classical : LocalClassical code allowed μ R

def Legal (allowed : Finset X → (X → Sig) → Prop) (μ : Finset X → ℝ)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) : Prop :=
  ∀ S, μ S ≠ 0 → ∀ g, ¬ allowed S g → (St.alice S).effect g = 0

abbrev AnalysisIndex (X Sig ι κ : Type) := (ι × (X → Sig)) ⊕ (κ × Sig)

local notation "N" => AnalysisIndex X Sig ι κ

/-- The two projected measurement families and their loss in analysis coordinates. -/
structure PreparedBlock (allowed : Finset X → (X → Sig) → Prop) (μ : Finset X → ℝ)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) (δ : ℝ) where
  V : Matrix N N ℂ
  pos : V.PosSemidef
  tr : (V * V).trace = 1
  left : Matrix N ι ℂ
  right : Matrix N κ ℂ
  left_iso : leftᴴ * left = 1
  right_iso : rightᴴ * right = 1
  coeff_eq : V = left * coeff St.state * rightᴴ
  alice : Finset X → POVM (X → Sig) N
  bob : X → POVM Sig N
  alice_proj : ∀ s, IsProjPOVM (alice s)
  bob_proj : ∀ x, IsProjPOVM (bob x)
  alice_legal : ∀ s, μ s ≠ 0 → ∀ g, ¬allowed s g → (alice s).effect g = 0
  alice_compress : ∀ s, compressPOVM left left_iso (alice s) = St.alice s
  bob_compress : ∀ x, compressPOVM right right_iso (bob x) = transposePOVM (St.bob x)
  hs_eq :
    dAB (queryWeight μ) Prod.snd (fun j => grp (fun (g : X → Sig) x => g x)
      (alice j.1).effect j.2) (fun x => (bob x).effect) V = 2 * δ

private lemma isProj_of_povm {m A : Type} [Fintype m] [DecidableEq m] [Fintype A] (M : POVM A m)
    (hM : IsProjPOVM M) : IsProjMeas M.effect :=
  ⟨fun a => ⟨(M.posSemidef a).isHermitian.eq, hM a⟩, M.sum_effect⟩

theorem projective_grouped {m : Type} [Fintype m] [DecidableEq m]
    (M : POVM (X → Sig) m) (hM : IsProjPOVM M) (x : X) :
    IsProjMeas (grp (fun (g : X → Sig) x => g x) M.effect x) := by
  classical
  have ho := Round.orth_of_sum_one (fun g => ⟨(M.posSemidef g).isHermitian.eq, hM g⟩)
    M.sum_effect
  refine ⟨fun a => ⟨?_, ?_⟩, (grp_sum _ _ _).trans M.sum_effect⟩
  · simp only [grp, conjTranspose_sum, fun g => (M.posSemidef g).isHermitian.eq]
  · rw [grp, Matrix.sum_mul]
    refine sum_congr rfl fun g hg => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem g hg]
    · exact hM g
    · intro g' _ hgg'
      exact ho g g' hgg'.symm

private lemma compress_compose {m k A : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] [Fintype A] (U : Matrix m ι ℂ) (W : Matrix k m ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hWU : (W * U)ᴴ * (W * U) = 1) (M : POVM A k) :
    compressPOVM (W * U) hWU M = compressPOVM U hU (compressPOVM W hW M) := by
  apply POVM.ext
  intro a
  simp only [compressPOVM, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype ι] in
private lemma iso_compose {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]
    (U : Matrix m ι ℂ) (W : Matrix k m ℂ) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    (W * U)ᴴ * (W * U) = 1 := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, hU]

set_option maxHeartbeats 600000 in
-- The dependent block game and the two isometries have different original dimensions.
/-- Produce a normalized PSD coefficient and projective response operators with exactly the
original symbol loss, together with their compressions onto the original input systems. -/
theorem exists_preparedBlock {C : Finset (X → Sig)} {μ : Finset X → ℝ} {χ R : ℝ}
    {allowed : Finset X → (X → Sig) → Prop} (h : Hyp C allowed μ χ R)
    (G : TwoProverGame (Finset X) X (X → Sig) Sig)
    (hG : IsBlockGame μ G) (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ)
    (hlegal : Legal allowed μ St) :
    Nonempty (PreparedBlock allowed μ St (1 - G.quantumWinProb St)) := by
  classical
  obtain ⟨g₀, hg₀⟩ := h.nonempty
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by have := h.pair.two_le_card; omega)
  let _ := hX
  let b₀ := g₀ (Classical.arbitrary X)
  let ok (s : Finset X) (g : X → Sig) := μ s = 0 ∨ allowed s g
  have hOk (s : Finset X) : ok s g₀ := by
    by_cases hs : μ s = 0
    · exact Or.inl hs
    · exact Or.inr (h.containsCode s hs g₀ hg₀)
  have h0 : ∀ s g, ¬ ok s g → (St.alice s).effect g = 0 := fun s g hg =>
    hlegal s (fun he => hg (Or.inl he)) g fun he => hg (Or.inr he)
  obtain ⟨St', U, W, hU, hW, hCoeff, hA, hB, hAP, hBP, hLegal', hprob⟩ :=
    projectiveStrategyDilation St g₀ b₀ ok (fun _ => g₀) hOk h0
  have hWin : G.quantumWinProb St' = G.quantumWinProb St := by
    rw [G.quantumWinProb_eq_sum, G.quantumWinProb_eq_sum]
    refine sum_congr rfl fun T _ => sum_congr rfl fun x _ => ?_
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs
    · exact hprob T x a b
    · rfl
  let P := positiveModel St'.state
  let A := fun s => extendPOVM P.U P.Uiso (St'.alice s) g₀
  let B := fun x => extendPOVM P.V P.Viso (transposePOVM (St'.bob x)) b₀
  have hAP' (s) : IsProjPOVM (A s) := extend_isProj _ _ _ _ (hAP s)
  have hBP' (x) : IsProjPOVM (B x) := extend_isProj _ _ _ _ (transpose_isProj _ (hBP x))
  have hUP := iso_compose U P.U hU P.Uiso
  have hWP := iso_compose W P.V hW P.Viso
  have hA' (s) : compressPOVM (P.U * U) hUP (A s) = St.alice s := by
    rw [compress_compose U P.U hU P.Uiso]
    dsimp only [A]
    rw [compress_extend, hA]
  have hB' (x) : compressPOVM (P.V * W) hWP (B x) = transposePOVM (St.bob x) := by
    rw [compress_compose W P.V hW P.Viso]
    dsimp only [B]
    rw [compress_extend, hB]
  have hCoeff' : P.X = (P.U * U) * coeff St.state * (P.V * W)ᴴ := by
    rw [P.coeff_eq, hCoeff, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨⟨P.X, P.pos, P.trace_sq_one St'.norm_state, P.U * U, P.V * W, hUP, hWP, hCoeff',
    A, B, hAP', hBP', ?_, hA', hB', ?_⟩⟩
  · intro s hs g hg
    have hne : g ≠ g₀ := fun he => hg (he.symm ▸ h.containsCode s hs g₀ hg₀)
    have hzero := hLegal' s g (fun hg' => hg'.elim hs hg)
    simp only [A, extendPOVM, hzero, hne, ite_false, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
  · let M := fun (j : Finset X × X) => grp (fun (g : X → Sig) x => g x) (A j.1).effect j.2
    have hM (j) : IsProjMeas (M j) := projective_grouped (A j.1) (hAP' j.1) j.2
    have hBN (x) := isProj_of_povm (B x) (hBP' x)
    rw [dAB_eq_double_loss (queryWeight μ) Prod.snd hM hBN P.pos.isHermitian, ← hWin]
    have hsum (s : Finset X) (x : X) :
        ∑ a, (M (s,x) a * P.X * (B x).effect a * P.X).trace.re =
          ∑ g, ∑ a, if G.accepts s x g a then St'.prob s x g a else 0 := by
      have he (g : X → Sig) (a : Sig) :
          (A s).effect g * P.X * (B x).effect a * P.X =
          (extendPOVM P.U P.Uiso (St'.alice s) g₀).effect g * P.X *
            (extendPOVM P.V P.Viso (transposePOVM (St'.bob x)) b₀).effect a * P.X := rfl
      have hp : ∀ g a, St'.prob s x g a = ((A s).effect g * P.X * (B x).effect a * P.X).trace.re :=
        fun g a => P.prob_extend (St'.alice s) (St'.bob x) g₀ g b₀ a
      simp only [hG.accepts]
      have hgroup :
          (∑ a, (M (s,x) a * P.X * (B x).effect a * P.X).trace.re) =
          ∑ g, ((A s).effect g * P.X * (B x).effect (g x) * P.X).trace.re := by
        unfold M grp
        simp only [Matrix.sum_mul, trace_sum, Complex.re_sum]
        exact (Filter.sum_eval (fun (g : X → Sig) x => g x) x
          (fun a g => ((A s).effect g * P.X * (B x).effect a * P.X).trace.re)).symm
      rw [hgroup]
      exact sum_congr rfl fun g _ => by rw [sum_ite_eq]; simp [hp]
    have htrace : (P.X * P.X).trace.re = 1 := by rw [P.trace_sq_one St'.norm_state, Complex.one_re]
    have hLoss : (∑ j : Finset X × X, queryWeight μ j * dsq P.X (M j) (B j.2).effect) =
        1 - G.quantumWinProb St' := by
      simp only [dsq, htrace, mul_sub, sum_sub_distrib, mul_one, query_sum h.pair]
      rw [G.quantumWinProb_eq_sum, Fintype.sum_prod_type]
      congr 1
      refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
      rw [hsum, hG.questions]
      unfold queryWeight
      simp only [QuantumStrategy.prob_eq]
      ring
    rw [hLoss]

end Papers.LowTotalDegree.ExtendedBlock
