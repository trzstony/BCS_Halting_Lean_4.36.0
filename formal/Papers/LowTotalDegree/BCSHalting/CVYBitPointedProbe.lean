module

public import Papers.LowTotalDegree.BCSHalting.CVYBitDecodeChain
public import Papers.LowTotalDegree.BCSHalting.CVYBitWordReadout
import Mathlib.Tactic

/-! The second punctured identification in the CVY bit proof. Averaging
over pointed directions gives a uniform outer point for each nonzero t.
The whole restriction can then be evaluated at the omitted anchor. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open RecoveryDistance (prob_map prob_mono)
open scoped BigOperators ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m s b : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "IWord" => Point F s → F
local notation "OWord" => Point F m → F

noncomputable def innerPullback (w : IWord) : Polynomial F :=
  momentRestrict s (cvyWordPolynomial s w)

theorem innerPullback_degree (w : IWord) (hb : s * 2 ^ (s - 1) ≤ b) :
    (innerPullback w).natDegree ≤ b :=
  (momentRestrict_natDegree_le _ (cvyWordPolynomial_degree s w)).trans hb

theorem innerPullback_eval (t : F) {w : IWord} (hw : w ∈ EndToEnd.code F s s) :
    (innerPullback w).eval t = w (momentPoint s t) :=
  (eval_momentRestrict _ _ _).trans (cvyWordPolynomial_eval hw _)

noncomputable def pointedRestriction (b : ℕ) (x v : Point F m) (w : OWord) : Polynomial F :=
  restrictLine (cvyWordPolynomial b w) x v

theorem pointedRestriction_degree (x v : Point F m) (w : OWord) :
    (pointedRestriction b x v w).natDegree ≤ b :=
  (natDegree_restrictLine_le _ _ _).trans (cvyWordPolynomial_degree b w)

theorem pointedRestriction_eval (x v : Point F m) (t : F) {w : OWord}
    (hw : w ∈ EndToEnd.code F m b) : (pointedRestriction b x v w).eval t = w (x + t • v) :=
  (eval_restrictLine _ _ _ _).trans (cvyWordPolynomial_eval hw _)

theorem cvyPointed_expect_uniform (x : Point F m) (f : Point F m → ℝ) :
    (𝔼 v : Point F m, 𝔼 t : NonzeroParameter F, f (x + t.val • v)) =
      𝔼 y : Point F m, f y := by
  rw [Finset.expect_comm]
  calc
    _ = (𝔼 _t : NonzeroParameter F, 𝔼 y : Point F m, f y) := by
      apply expect_congr rfl
      intro t _
      exact Fintype.expect_equiv ((Equiv.smulRight t.property).trans (Equiv.addLeft x)) _ _
        fun _ => rfl
    _ = _ := Fintype.expect_const _

/-- The Alice inner answer for each pointed direction and the Bob outer
answer agree on the whole pointed restriction with a linear error bound. -/
theorem cvyPointed_whole {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : 2 * b + 1 ≤ Fintype.card F) (hb : s * 2 ^ (s - 1) ≤ b) (x : Point F m)
    (L : Point F m → POVM IWord ι) (B : Point F m → POVM F κ)
    (P : POVM OWord ι) (Q : POVM OWord κ) (hL : ∀ v w, w ∉ EndToEnd.code F s s → (L v).effect w = 0)
    (hQ : ∀ w ∉ EndToEnd.code F m b, Q.effect w = 0) :
    (𝔼 v : Point F m, prob ρ (L v) Q (fun a w => innerPullback a ≠ pointedRestriction b x v w)) ≤
      6 * ((𝔼 v : Point F m, 𝔼 t : NonzeroParameter F, prob ρ (L v) (B (x + t.val • v))
        (fun a c => a (momentPoint s t.val) ≠ c)) +
        (𝔼 y : Point F m, prob ρ P (B y) (fun w c => w y ≠ c)) + prob ρ P Q (· ≠ ·)) := by
  let X (v : Point F m) (t : NonzeroParameter F) := prob ρ (L v) (B (x + t.val • v))
    (fun a c => a (momentPoint s t.val) ≠ c)
  let Y (y : Point F m) := prob ρ P (B y) (fun w c => w y ≠ c)
  let G := prob ρ P Q (· ≠ ·)
  have hstep (v : Point F m) :
      prob ρ (L v) Q (fun a w => innerPullback a ≠ pointedRestriction b x v w) ≤
        6 * ((𝔼 t : NonzeroParameter F, X v t) +
          (𝔼 t : NonzeroParameter F, Y (x + t.val • v)) + G) := by
    let E (t : NonzeroParameter F) := mapOutcome (fun w => w (x + t.val • v)) P
    have h := cvyPuncturedChain hρ hq (L v) Q innerPullback (pointedRestriction b x v)
      (fun a => innerPullback_degree a hb) (pointedRestriction_degree x v)
      (fun t => B (x + t.val • v)) E
    have hfirst (t : NonzeroParameter F) :
        prob ρ (L v) (B (x + t.val • v)) (fun a c => (innerPullback a).eval t.val ≠ c) = X v t := by
      apply cvy_prob_congr_supported
      intro a c ha _
      have hmem : a ∈ EndToEnd.code F s s := by
        by_contra hn
        exact ha (hL _ _ hn)
      change _ ↔ a (momentPoint s t.val) ≠ c
      rw [innerPullback_eval t.val hmem]
    have hsecond (t : NonzeroParameter F) :
        prob ρ (E t) (B (x + t.val • v)) (· ≠ ·) = Y (x + t.val • v) := by
      have he := prob_map hρ P (B (x + t.val • v)) (fun w => w (x + t.val • v)) id (· ≠ ·)
      rwa [mapOutcome_id] at he
    have hthird (t : NonzeroParameter F) :
        prob ρ (E t) Q (fun z w => z ≠ (pointedRestriction b x v w).eval t.val) ≤ G := by
      have he := prob_map hρ P Q (fun w => w (x + t.val • v)) id
        (fun z w => z ≠ (pointedRestriction b x v w).eval t.val)
      rw [mapOutcome_id] at he
      change _ = _ at he
      rw [he]
      refine (cvy_prob_congr_supported ρ P Q _
        (fun a w => a (x + t.val • v) ≠ w (x + t.val • v)) ?_).le.trans ?_
      · intro a w _ hw
        have hmem : w ∈ EndToEnd.code F m b := by
          by_contra hn
          exact hw (hQ _ hn)
        rw [id_eq, pointedRestriction_eval x v t.val hmem]
      · exact prob_mono hρ P Q (fun _ _ hne heq => hne (congrFun heq _))
    simp only [hfirst, hsecond] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 6))
    apply add_le_add le_rfl
    rw [← Fintype.expect_const (ι := NonzeroParameter F) G]
    exact expect_le_expect fun t _ => hthird t
  change _ ≤ 6 * ((𝔼 v : Point F m, 𝔼 t : NonzeroParameter F, X v t) +
    (𝔼 y : Point F m, Y y) + G)
  calc
    _ ≤ 𝔼 v : Point F m, 6 * ((𝔼 t : NonzeroParameter F, X v t) +
        (𝔼 t : NonzeroParameter F, Y (x + t.val • v)) + G) :=
      expect_le_expect fun v _ => hstep v
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        cvyPointed_expect_uniform]

/-- Evaluation at the omitted anchor is a deterministic consequence of
whole pointed restriction equality. -/
theorem cvyPointed_anchor_le {ρ : Density} (hρ : ρ.PosSemidef) (x v : Point F m)
    (L : POVM IWord ι) (Q : POVM OWord κ)
    (hL : ∀ w ∉ EndToEnd.code F s s, L.effect w = 0)
    (hQ : ∀ w ∉ EndToEnd.code F m b, Q.effect w = 0) (lambda : F → Bit) :
    prob ρ L Q (fun a w => lambda (a (momentPoint s 0)) ≠ lambda (w x)) ≤
      prob ρ L Q (fun a w => innerPullback a ≠ pointedRestriction b x v w) := by
  refine (cvy_prob_congr_supported ρ L Q _
    (fun a w => lambda ((innerPullback a).eval 0) ≠
      lambda ((pointedRestriction b x v w).eval 0)) ?_).le.trans ?_
  · intro a w ha hw
    have ha' : a ∈ EndToEnd.code F s s := by
      by_contra hn
      exact ha (hL a hn)
    have hw' : w ∈ EndToEnd.code F m b := by
      by_contra hn
      exact hw (hQ w hn)
    rw [innerPullback_eval 0 ha', pointedRestriction_eval x v 0 hw', zero_smul, add_zero]
  · exact prob_mono hρ L Q (fun _ _ hn he => hn (congrArg (fun p => lambda (p.eval 0)) he))

end Papers.LowTotalDegree.BCSHalting.CVY
