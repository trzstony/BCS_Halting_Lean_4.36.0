module

public import Papers.LowTotalDegree.StrategyDilation
public import Papers.LowTotalDegree.ResidualBoost
import Mathlib.Tactic

/-! Positive square, projective data used in the operator analysis of the block game.
The isometries remember the original spaces for the final rounding. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Matrix Finset Cslib.PCP Cslib.Quantum StrategyMatrix Comparison
open _root_.Papers.LowTotalDegree.Filter FilterIteration ResidualBoost
open scoped ComplexOrder

variable {X Sig ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev AnalysisIndex (X Sig ι κ : Type) := (ι × (X → Sig)) ⊕ (κ × Sig)

local notation "N" => AnalysisIndex X Sig ι κ

/-- The two projected measurement families and their loss in analysis coordinates. -/
structure PreparedBlock (C : Finset (X → Sig)) (μ : Finset X → ℝ)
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
  alice_legal : ∀ s, μ s ≠ 0 → ∀ g, ¬Legal C s g → (alice s).effect g = 0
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
    (h : BlockHyp C μ χ R) (G : TwoProverGame (Finset X) X (X → Sig) Sig)
    (hG : IsBlockGame μ G) (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ)
    (hlegal : LegalStrategy C μ St) :
    Nonempty (PreparedBlock C μ St (1 - G.quantumWinProb St)) := by
  classical
  obtain ⟨g₀, hg₀⟩ := h.nonempty
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by have := h.pair.two_le_card; omega)
  let _ := hX
  let b₀ := g₀ (Classical.arbitrary X)
  obtain ⟨St', U, W, hU, hW, hCoeff, hA, hB, hAP, hBP, hLegal', hWin⟩ :=
    dilate_block h G St hlegal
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
    have hne : g ≠ g₀ := fun he => hg ⟨g₀, hg₀, fun x _ => congrFun he x⟩
    simp only [A, extendPOVM, hLegal' s hs g hg, hne, ite_false, Matrix.mul_zero,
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

end Papers.LowTotalDegree.EndToEnd
