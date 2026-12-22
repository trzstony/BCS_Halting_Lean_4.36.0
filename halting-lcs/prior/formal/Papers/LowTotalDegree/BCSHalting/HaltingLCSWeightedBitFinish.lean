module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitLaw
public import Papers.LowTotalDegree.BCSHalting.CVYBitFinish
import Mathlib.Tactic

/-! Weighted probe promotion and projective coarsening. The geometric
pointwise arguments are exactly the prior CVY ones. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open RecoveryDistance (prob_mono prob_map)
open scoped BigOperators ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

section Coarsen
variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] [Nonempty V] {k : ℕ}

/-- Coarsen the original projective measurement and take exactly the same
weighted marginal as the queried bit law. -/
theorem coarsen_projective_bits {ρ : Density} (hρ : ρ.PosSemidef) (ξ : PMF (Fin k))
    (P : POVM A ι) (Q : POVM A κ) (hP : EndToEnd.IsProjPOVM P)
    (L : Fin k → V → POVM B ι) (Bob : Fin k → POVM Bit κ)
    (read : A → Fin k → Bit) (pointed : Fin k → V → B → Bit) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      bitRealExpect ξ (fun i => prob ρ M (Bob i) (fun a b => a i ≠ b)) ≤ 3 * (
        prob ρ P Q (· ≠ ·) +
        bitRealExpect ξ (fun i => 𝔼 v : V,
          prob ρ (L i v) Q (fun a b => pointed i v a ≠ read b i)) +
        bitRealExpect ξ (fun i => 𝔼 v : V,
          prob ρ (L i v) (Bob i) (fun a b => pointed i v a ≠ b))) := by
  let M := mapOutcome read P
  let X := prob ρ P Q (· ≠ ·)
  let Y (i : Fin k) (v : V) := prob ρ (L i v) Q (fun a b => pointed i v a ≠ read b i)
  let Z (i : Fin k) (v : V) := prob ρ (L i v) (Bob i) (fun a b => pointed i v a ≠ b)
  let W (i : Fin k) := prob ρ M (Bob i) (fun a b => a i ≠ b)
  refine ⟨M, mapOutcome_isProj _ _ hP, ?_⟩
  have h (i : Fin k) (v : V) : W i ≤ 3 * (X + Y i v + Z i v) := by
    have he := prob_map hρ P (Bob i) read id (fun a b => a i ≠ b)
    rw [mapOutcome_id] at he
    change W i = _ at he
    have hc := cvyReadoutChain hρ P (L i v) Q (Bob i)
      (fun a => read a i) (pointed i v) (fun a => read a i) id
    rw [he]
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3))
    have hstep := prob_mono hρ P Q (worse := (· ≠ ·))
      (fun a b (hn : read a i ≠ read b i) heq => hn (congrArg (fun x => read x i) heq))
    change _ ≤ X at hstep
    change _ + Y i v + Z i v ≤ X + Y i v + Z i v
    linarith
  change bitRealExpect ξ W ≤ 3 * (X + bitRealExpect ξ (fun i => 𝔼 v : V, Y i v) +
    bitRealExpect ξ (fun i => 𝔼 v : V, Z i v))
  calc
    _ = bitRealExpect ξ (fun i => 𝔼 _v : V, W i) := by simp only [Fintype.expect_const]
    _ ≤ bitRealExpect ξ (fun i => 𝔼 v : V, 3 * (X + Y i v + Z i v)) :=
      realExpect_mono ξ fun i => expect_le_expect fun v _ => h i v
    _ = _ := by
      simp only [← Finset.mul_expect, expect_add_distrib, Fintype.expect_const,
        realExpect_const_mul, realExpect_add, realExpect_const]

end Coarsen

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m s b k : ℕ}
local notation "IWord" => Point F s → F
local notation "OWord" => Point F m → F

section Promote
variable {J T R : Type} [Fintype T] [Fintype R]

/-- Average the existing pointwise probe chain under any prescribed law on
visible probe labels, without dividing by mass at a single label. -/
theorem branch_promote {ρ : Density} (hρ : ρ.PosSemidef) (ω : PMF T)
    (hq : 2 * s + 1 ≤ Fintype.card F) (j : T → J) (t : T → F) (read : F → R)
    (H : J → F → Point F s → POVM (Coefficients F s) ι)
    (B : J → Point F s → POVM F κ) (P : J → POVM IWord ι) (Q : J → POVM IWord κ)
    (N : T → POVM R κ) (hQ : ∀ j w, w ∉ EndToEnd.code F s s → (Q j).effect w = 0)
    {e K : ℝ}
    (hHidden : bitRealExpect ω (fun a => 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
      prob ρ (H (j a) (t a) z) (B (j a) (probePoint (t a) z u.val))
        (fun c y => coefficientEval s u.val c ≠ y)) ≤ 16 * e)
    (hDirect : bitRealExpect ω (fun a => 𝔼 z : Point F s,
      prob ρ (H (j a) (t a) z) (N a) (fun c y => read (coefficientEval s 0 c) ≠ y)) ≤ 16 * e)
    (hPredict : bitRealExpect ω (fun a => 𝔼 y : Point F s, prob ρ (P (j a)) (B (j a) y)
      (fun w c => w y ≠ c)) ≤ 4 * K * e)
    (hGlobal : bitRealExpect ω (fun a => prob ρ (P (j a)) (Q (j a)) (· ≠ ·)) ≤ 4 * K * e) :
    bitRealExpect ω (fun a =>
      prob ρ (P (j a)) (N a) (fun w y => read (w (momentPoint s (t a))) ≠ y)) ≤
      cvyProbeConstant K * e := by
  let X (a : T) := 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
    prob ρ (H (j a) (t a) z) (B (j a) (probePoint (t a) z u.val))
      (fun c y => coefficientEval s u.val c ≠ y)
  let Y (a : T) := 𝔼 y : Point F s, prob ρ (P (j a)) (B (j a) y) (fun w c => w y ≠ c)
  let G (a : T) := prob ρ (P (j a)) (Q (j a)) (· ≠ ·)
  let D (a : T) := 𝔼 z : Point F s,
    prob ρ (H (j a) (t a) z) (N a) (fun c y => read (coefficientEval s 0 c) ≠ y)
  calc
    _ ≤ bitRealExpect ω (fun a => 3 * (G a + 6 * (X a + Y a + G a) + D a)) := by
      exact realExpect_mono ω fun a =>
        cvyDirectProbe_readout hρ hq (t a) (H (j a) (t a)) (B (j a)) (P (j a)) (Q (j a))
          (hQ (j a)) read (N a)
    _ = 3 * (bitRealExpect ω G + 6 * (bitRealExpect ω X + bitRealExpect ω Y +
        bitRealExpect ω G) + bitRealExpect ω D) := by
      simp only [realExpect_const_mul, realExpect_add]
    _ ≤ _ := cvyProbe_budget hHidden hDirect hPredict hGlobal

end Promote

/-- Weighted pointed restriction and final coarsening against the same
original designated bit question. -/
theorem finish {ρ : Density} (hρ : ρ.PosSemidef) (ξ : PMF (Fin k))
    (hq : 2 * b + 1 ≤ Fintype.card F) (hb : s * 2 ^ (s - 1) ≤ b)
    (locations : Fin k → Point F m)
    (P : POVM OWord ι) (Q : POVM OWord κ) (hP : EndToEnd.IsProjPOVM P)
    (hQ : ∀ w ∉ EndToEnd.code F m b, Q.effect w = 0)
    (L : Fin k → Point F m → POVM IWord ι)
    (hL : ∀ i v w, w ∉ EndToEnd.code F s s → (L i v).effect w = 0)
    (B : Point F m → POVM F κ) (Bob : Fin k → POVM Bit κ) (lambda : F → Bit) {e K : ℝ}
    (hAway : bitRealExpect ξ (fun i => 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
      prob ρ (L i v) (B (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)) ≤
        cvyProbeConstant K * e)
    (hPredict : (𝔼 y : Point F m, prob ρ P (B y) (fun w c => w y ≠ c)) ≤
      K * cvyProbeConstant K * e)
    (hGlobal : prob ρ P Q (· ≠ ·) ≤ K * cvyProbeConstant K * e)
    (hZero : bitRealExpect ξ (fun i => 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
      (fun a c => lambda (a (momentPoint s 0)) ≠ c)) ≤ cvyProbeConstant K * e) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      bitRealExpect ξ (fun i => prob ρ M (Bob i) (fun a c => a i ≠ c)) ≤
        (21 + 39 * K) * cvyProbeConstant K * e := by
  let A (i : Fin k) (v : Point F m) := prob ρ (L i v) Q
    (fun a w => lambda (a (momentPoint s 0)) ≠ lambda (w (locations i)))
  let X (i : Fin k) := 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
    prob ρ (L i v) (B (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)
  let Y := 𝔼 y : Point F m, prob ρ P (B y) (fun w c => w y ≠ c)
  let G := prob ρ P Q (· ≠ ·)
  let C := bitRealExpect ξ (fun i => 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
    (fun a c => lambda (a (momentPoint s 0)) ≠ c))
  have hAi (i : Fin k) : (𝔼 v : Point F m, A i v) ≤ 6 * (X i + Y + G) := by
    refine le_trans ?_ (cvyPointed_whole hρ hq hb (locations i) (L i) B P Q (hL i) hQ)
    exact expect_le_expect fun v _ =>
      cvyPointed_anchor_le hρ (locations i) v (L i v) Q (hL i v) hQ lambda
  have hA : bitRealExpect ξ (fun i => 𝔼 v : Point F m, A i v) ≤
      6 * cvyProbeConstant K * (1 + 2 * K) * e := by
    calc
      _ ≤ bitRealExpect ξ (fun i => 6 * (X i + Y + G)) := realExpect_mono ξ hAi
      _ = 6 * (bitRealExpect ξ X + Y + G) := by
        simp only [realExpect_const_mul, realExpect_add, realExpect_const]
      _ ≤ _ := by
        change bitRealExpect ξ X ≤ _ at hAway
        change Y ≤ _ at hPredict
        change G ≤ _ at hGlobal
        linarith
  obtain ⟨M, hM, hloss⟩ := coarsen_projective_bits hρ ξ P Q hP L Bob
    (fun w i => lambda (w (locations i))) (fun _ _ a => lambda (a (momentPoint s 0)))
  refine ⟨M, hM, hloss.trans ?_⟩
  change 3 * (G + bitRealExpect ξ (fun i => 𝔼 v : Point F m, A i v) + C) ≤ _
  exact cvyCoarsening_budget hA hGlobal hZero

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
