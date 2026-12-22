module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLineCorrection
import Mathlib.Tactic

/-! Ordered punctured curves: exact marginal, classical repair cost, and
quarter separation from candidate polynomials satisfying the prescribed
node predicate. No hypothesis that curve locations are distinct is used. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection

open Finset Polynomial ProjectionPCPCurves ProjectionPCPCurveRestriction
open HaltingLCSKernelViews HaltingLCSKernelLineCorrection
open scoped BigOperators

variable {F B I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype B] [Fintype I] [DecidableEq I] {p : ℕ}

abbrev Point (I F : Type) := I → F
abbrev Slot (nodes : Fin p → F) := { t // t ∈ outside nodes } × B

def read (nodes : Fin p → F) (points : Fin p → Point I F)
    (noise : Point I F) (raw : Point I F → B → Bool) :
    Slot (B := B) nodes → Bool :=
  fun s => raw (point nodes points noise s.1.val) s.2

def proofWord (nodes : Fin p → F) (enc : F → B → Bool) (P : F[X]) :
    Slot (B := B) nodes → Bool := fun s => enc (P.eval s.1.val) s.2

def relDist {T : Type} [Fintype T] (a b : T → Bool) : ℝ :=
  (hammingDist a b : ℝ) / Fintype.card T

theorem relDist_triangle {T : Type} [Fintype T] (x y z : T → Bool) :
    relDist x z ≤ relDist x y + relDist y z := by
  unfold relDist
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle _ _ _) (by positivity)

theorem relDist_expect {T : Type} [Fintype T] (a b : T → Bool) :
    relDist a b = 𝔼 i : T, if a i ≠ b i then (1 : ℝ) else 0 := by
  classical
  simp only [relDist, Fintype.expect_eq_sum_div_card, Finset.sum_boole, hammingDist]

theorem relDist_prod {T U : Type} [Fintype T] [Fintype U] (a b : T × U → Bool) :
    relDist a b = 𝔼 i : T, relDist (fun j => a (i,j)) (fun j => b (i,j)) := by
  simp only [relDist_expect]
  exact Finset.expect_product (univ : Finset T) (univ : Finset U)
    (fun s => if a s ≠ b s then (1 : ℝ) else 0)

omit [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] in
/-- Agreement with each included polynomial node is exact, even when
different prescribed parameters have the same associated table location. -/
theorem nodes_eval (nodes : Fin p → F) (hn : Function.Injective nodes)
    (points : Fin p → Point I F) (noise : Point I F) (P : MvPolynomial I F) :
    (fun a => (restrict (curve nodes points noise) P).eval (nodes a)) =
      fun a => MvPolynomial.eval (points a) P := by
  funext a
  rw [eval_curve_restrict, point_at_node _ hn]

theorem curve_replace_cost (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (points : Fin p → Point I F)
    (raw target : Point I F → B → Bool) :
    (𝔼 noise : Point I F, relDist (read nodes points noise raw) (read nodes points noise target)) =
      𝔼 z : Point I F, relDist (raw z) (target z) := by
  classical
  simp only [relDist_prod, read]
  rw [expect_comm]
  calc
    (𝔼 t : {t // t ∈ outside nodes}, 𝔼 w : Point I F,
        relDist (raw (point nodes points w t.val)) (target (point nodes points w t.val))) =
      𝔼 t ∈ outside nodes, 𝔼 w : Point I F,
        relDist (raw (point nodes points w t)) (target (point nodes points w t)) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
      congr 1
      exact Finset.sum_attach (outside nodes) (fun t => 𝔼 w : Point I F,
        relDist (raw (point nodes points w t)) (target (point nodes points w t)))
    _ = _ := expect_outside_point nodes hn hroom points (fun z => relDist (raw z) (target z))

theorem proofWord_count (nodes : Fin p → F) (enc : F → B → Bool) (P Q : F[X]) :
    hammingDist (proofWord nodes enc P) (proofWord nodes enc Q) =
      encodedMismatch enc (outside nodes) P Q := by
  classical
  have count {T : Type} [Fintype T] (a b : T → Bool) :
      hammingDist a b = ∑ i, if a i ≠ b i then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    rfl
  rw [count, Fintype.sum_prod_type, encodedMismatch,
    ← Finset.sum_attach (outside nodes) (fun t => hammingDist (enc (P.eval t)) (enc (Q.eval t))),
    Finset.univ_eq_attach]
  refine sum_congr rfl fun t _ => ?_
  rw [count]
  rfl

variable [Nonempty B]

theorem proofWord_separation (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (enc : F → B → Bool)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    {d : ℕ} (hd : 2 * d ≤ Fintype.card F - p)
    (P Q : F[X]) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) (hne : P ≠ Q) :
    1 / 4 ≤ relDist (proofWord nodes enc P) (proofWord nodes enc Q) := by
  have h := quarter_separation enc he (outside nodes) P Q d hp hq
    (by rwa [card_outside nodes hn]) hne
  rw [relDist, proofWord_count, Fintype.card_prod, Fintype.card_coe]
  have hcard : 0 < Fintype.card (Slot (B := B) nodes) := by
    rw [Fintype.card_prod, Fintype.card_coe, card_outside nodes hn]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hroom) Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_coe] at hcard
  apply (le_div_iff₀ (by exact_mod_cast hcard)).mpr
  have hr : ((outside nodes).card * Fintype.card B : ℝ) ≤
      4 * (encodedMismatch enc (outside nodes) P Q : ℝ) := by exact_mod_cast h
  push_cast
  linarith only [hr]

set_option linter.unusedFintypeInType false in
omit [DecidableEq I] in
/-- Applied pointwise to the nearest legal answer, the corrected curve has
quarter-distance whenever its exact prescribed node values fail. -/
theorem bad_nodes_cost (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (points : Fin p → Point I F)
    (noise : Point I F) (enc : F → B → Bool)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    {d : ℕ} (hd : 2 * (d * p) ≤ Fintype.card F - p)
    (P : MvPolynomial I F) (hp : P.totalDegree ≤ d)
    (Q : F[X]) (hq : Q.natDegree ≤ d * p) (legal : (Fin p → F) → Prop)
    (hbad : ¬legal (fun a => MvPolynomial.eval (points a) P))
    (hgood : legal fun a => Q.eval (nodes a)) :
    1 / 4 ≤ relDist (read nodes points noise (fun z => enc (MvPolynomial.eval z P)))
      (proofWord nodes enc Q) := by
  have hR : restrict (curve nodes points noise) P ≠ Q := by
    intro h
    apply hbad
    rw [← nodes_eval nodes hn points noise P, h]
    exact hgood
  have hs := proofWord_separation nodes hn hroom enc he hd _ Q
    (natDegree_curve_restrict_le nodes hn points noise P hp) hq hR
  have heq : proofWord nodes enc (restrict (curve nodes points noise) P) =
      read nodes points noise (fun z => enc (MvPolynomial.eval z P)) := by
    funext s
    exact congrArg (fun z => enc z s.2) (eval_curve_restrict nodes points noise P s.1.val)
  rwa [heq] at hs

/-- Testing any node residual that is necessarily zero on legal answers:
its failing fraction is bounded by four times the original branch loss
plus the exact global replacement cost. The candidate can be chosen
separately per full draw, including its noise vector. -/
theorem failed_fraction_le {J : Type} [Fintype J] [Nonempty J]
    (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (points : J → Fin p → Point I F)
    (raw : Point I F → B → Bool) (enc : F → B → Bool)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    {d : ℕ} (hd : 2 * (d * p) ≤ Fintype.card F - p)
    (P : MvPolynomial I F) (hp : P.totalDegree ≤ d)
    (candidate : J → Point I F → F[X])
    (hq : ∀ j w, (candidate j w).natDegree ≤ d * p)
    (legal : J → (Fin p → F) → Prop)
    (hgood : ∀ j w, legal j (fun a => (candidate j w).eval (nodes a)))
    (bad : J → Prop) [DecidablePred bad]
    (hbad : ∀ j, bad j → ¬legal j (fun a => MvPolynomial.eval (points j a) P)) :
    (𝔼 j : J, if bad j then (1 / 4 : ℝ) else 0) ≤
      (𝔼 j : J, 𝔼 w : Point I F,
        relDist (read nodes (points j) w raw) (proofWord nodes enc (candidate j w))) +
      (𝔼 z : Point I F, relDist (raw z) (enc (MvPolynomial.eval z P))) := by
  let target (z : Point I F) := enc (MvPolynomial.eval z P)
  let loss (j : J) (w : Point I F) :=
    relDist (read nodes (points j) w raw) (proofWord nodes enc (candidate j w))
  let shift (j : J) (w : Point I F) :=
    relDist (read nodes (points j) w raw) (read nodes (points j) w target)
  have tri (j : J) (w : Point I F) :
      (if bad j then (1 / 4 : ℝ) else 0) ≤ loss j w + shift j w := by
    by_cases h : bad j
    · rw [ite_eq_left h, add_comm]
      refine (bad_nodes_cost nodes hn hroom (points j) w enc he hd P hp (candidate j w)
        (hq j w) (legal j) (hbad j h) (hgood j w)).trans ?_
      have hi := relDist_triangle (read nodes (points j) w target)
        (read nodes (points j) w raw) (proofWord nodes enc (candidate j w))
      simpa only [shift, loss, relDist, hammingDist_comm (read nodes (points j) w target)
        (read nodes (points j) w raw)] using hi
    · rw [ite_eq_right h]
      unfold loss shift relDist
      positivity
  calc
    _ ≤ (𝔼 j : J, 𝔼 w : Point I F, (loss j w + shift j w)) := by
      apply expect_le_expect
      intro j _
      have h := expect_le_expect (s := (univ : Finset (Point I F)))
        (fun w _ => tri j w)
      simpa only [expect_const univ_nonempty] using h
    _ = _ := by
      simp only [expect_add_distrib, shift, curve_replace_cost nodes hn hroom,
        expect_const univ_nonempty, target, loss]

theorem relDist_sum_halves {T : Type} [Fintype T]
    (a b c d : T → Bool) :
    relDist (Sum.elim a b) (Sum.elim c d) = (relDist a c + relDist b d) / 2 := by
  simp only [relDist_expect, Fintype.expect_eq_sum_div_card,
    Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add, Sum.elim_inl, Sum.elim_inr]
  rw [← add_div, div_div, ← two_mul, mul_comm (2 : ℝ)]
  rfl

def readLink (nodes : Fin p → F) (points : Fin p → Point I F) (w : Point I F)
    (raw : Point I F → B → Bool) (bit : Bool) :
    Slot (B := B) nodes ⊕ Slot (B := B) nodes → Bool :=
  Sum.elim (read nodes points w raw) (fun _ => bit)

def proofLink (nodes : Fin p → F) (enc : F → B → Bool) (lambda : F → Bool)
    (t : F) (Q : F[X]) : Slot (B := B) nodes ⊕ Slot (B := B) nodes → Bool :=
  Sum.elim (proofWord nodes enc Q) (fun _ => lambda (Q.eval t))

set_option linter.unusedFintypeInType false in
omit [DecidableEq I] in
/-- The actual link word pays at least one eighth if the input differs
from the prescribed value. This used equal slot counts on both halves,
not a modified distribution that collapses the repeated input slots. -/
theorem bad_link_cost (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (points : Fin p → Point I F) (w : Point I F)
    (enc : F → B → Bool)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    {d : ℕ} (hd : 2 * (d * p) ≤ Fintype.card F - p)
    (P : MvPolynomial I F) (hp : P.totalDegree ≤ d)
    (Q : F[X]) (hq : Q.natDegree ≤ d * p)
    (lambda : F → Bool) (i : Fin p) (b : Bool)
    (hbad : b ≠ lambda (MvPolynomial.eval (points i) P)) :
    1 / 8 ≤ relDist
      (readLink nodes points w (fun z => enc (MvPolynomial.eval z P)) b)
      (proofLink nodes enc lambda (nodes i) Q) := by
  let R := restrict (curve nodes points w) P
  have hnode : R.eval (nodes i) = MvPolynomial.eval (points i) P :=
    congrFun (nodes_eval nodes hn points w P) i
  have bad : b ≠ lambda (R.eval (nodes i)) := by rwa [hnode]
  have heq : read nodes points w (fun z => enc (MvPolynomial.eval z P)) =
      proofWord nodes enc R := by
    funext s
    exact congrArg (fun z => enc z s.2) (eval_curve_restrict nodes points w P s.1.val).symm
  rw [readLink, proofLink, relDist_sum_halves, heq]
  have hnslots : Nonempty (Slot (B := B) nodes) := by
    obtain ⟨x, hx⟩ := card_pos.mp
      (by rw [card_outside nodes hn]; exact Nat.sub_pos_of_lt hroom :
        0 < (outside nodes).card)
    exact ⟨⟨⟨x, hx⟩, Classical.choice inferInstance⟩⟩
  by_cases h : b = lambda (Q.eval (nodes i))
  · have hne : R ≠ Q := fun e => bad (e ▸ h)
    have hs := proofWord_separation nodes hn hroom enc he hd R Q
      (natDegree_curve_restrict_le nodes hn points w P hp) hq hne
    have hnon : 0 ≤ relDist (fun _ : Slot (B := B) nodes => b)
        (fun _ : Slot (B := B) nodes => lambda (Q.eval (nodes i))) := by
      unfold relDist
      positivity
    linarith only [hs, hnon]
  · have hc : relDist (fun _ : Slot (B := B) nodes => b)
        (fun _ : Slot (B := B) nodes => lambda (Q.eval (nodes i))) = 1 := by
      simp only [relDist_expect, expect_const univ_nonempty]
      exact ite_eq_left h
    rw [hc]
    have hr : 0 ≤ relDist (proofWord nodes enc R) (proofWord nodes enc Q) := by
      unfold relDist
      positivity
    linarith only [hr]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
