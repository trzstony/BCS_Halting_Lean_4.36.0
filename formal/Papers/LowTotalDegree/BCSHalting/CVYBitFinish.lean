module

public import Papers.LowTotalDegree.BCSHalting.CVYBitDirectProbe
public import Papers.LowTotalDegree.BCSHalting.CVYBitPointedProbe
public import Papers.LowTotalDegree.BCSHalting.CVYBitBudgets
import Mathlib.Tactic

/-! Averaging the direct-probe promotion over any of the exact sampler
branches, and completing the pointed-to-projective-bit implication from
those decoded branch estimates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m s b k : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "IWord" => Point F s → F
local notation "OWord" => Point F m → F

section Promote

variable {J T R : Type} [Fintype T] [Fintype R]

/-- A single averaging lemma covers ordinary, pointed-nonzero, and pointed
zero direct comparisons, using the correct readout space in each case. -/
theorem cvyBranch_promote {ρ : Density} (hρ : ρ.PosSemidef) (hq : 2 * s + 1 ≤ Fintype.card F)
    (j : T → J) (t : T → F) (read : F → R)
    (H : J → F → Point F s → POVM (Coefficients F s) ι)
    (B : J → Point F s → POVM F κ) (P : J → POVM IWord ι) (Q : J → POVM IWord κ)
    (N : T → POVM R κ) (hQ : ∀ j w, w ∉ EndToEnd.code F s s → (Q j).effect w = 0)
    {e K : ℝ}
    (hHidden : (𝔼 a : T, 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
      prob ρ (H (j a) (t a) z) (B (j a) (probePoint (t a) z u.val))
        (fun c y => coefficientEval s u.val c ≠ y)) ≤ 16 * e)
    (hDirect : (𝔼 a : T, 𝔼 z : Point F s,
      prob ρ (H (j a) (t a) z) (N a) (fun c y => read (coefficientEval s 0 c) ≠ y)) ≤ 16 * e)
    (hPredict : (𝔼 a : T, 𝔼 y : Point F s, prob ρ (P (j a)) (B (j a) y)
      (fun w c => w y ≠ c)) ≤ 4 * K * e)
    (hGlobal : (𝔼 a : T, prob ρ (P (j a)) (Q (j a)) (· ≠ ·)) ≤ 4 * K * e) :
    (𝔼 a : T, prob ρ (P (j a)) (N a) (fun w y => read (w (momentPoint s (t a))) ≠ y)) ≤
      cvyProbeConstant K * e := by
  let X (a : T) := 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
    prob ρ (H (j a) (t a) z) (B (j a) (probePoint (t a) z u.val))
      (fun c y => coefficientEval s u.val c ≠ y)
  let Y (a : T) := 𝔼 y : Point F s, prob ρ (P (j a)) (B (j a) y) (fun w c => w y ≠ c)
  let G (a : T) := prob ρ (P (j a)) (Q (j a)) (· ≠ ·)
  let D (a : T) := 𝔼 z : Point F s,
    prob ρ (H (j a) (t a) z) (N a) (fun c y => read (coefficientEval s 0 c) ≠ y)
  calc
    _ ≤ 𝔼 a : T, 3 * (G a + 6 * (X a + Y a + G a) + D a) := by
      exact expect_le_expect fun a _ =>
        cvyDirectProbe_readout hρ hq (t a) (H (j a) (t a)) (B (j a)) (P (j a)) (Q (j a))
          (hQ (j a)) read (N a)
    _ = 3 * ((𝔼 a : T, G a) + 6 * ((𝔼 a : T, X a) + (𝔼 a : T, Y a) + (𝔼 a : T, G a)) +
        (𝔼 a : T, D a)) := by
      simp only [← mul_expect, expect_add_distrib]
    _ ≤ _ := cvyProbe_budget hHidden hDirect hPredict hGlobal

end Promote

section Finish

/-- Once the ordinary outer decoder and promoted direct branches are available,
the pointed step and coarse-graining give the original-space projective
bit-string measurement with an explicit absolute linear constant. -/
theorem cvyFinish {ρ : Density} (hρ : ρ.PosSemidef) (hq : 2 * b + 1 ≤ Fintype.card F)
    (hb : s * 2 ^ (s - 1) ≤ b) (hk : 0 < k) (locations : Fin k → Point F m)
    (P : POVM OWord ι) (Q : POVM OWord κ) (hP : EndToEnd.IsProjPOVM P)
    (hQ : ∀ w ∉ EndToEnd.code F m b, Q.effect w = 0)
    (L : Fin k → Point F m → POVM IWord ι)
    (hL : ∀ i v w, w ∉ EndToEnd.code F s s → (L i v).effect w = 0)
    (B : Point F m → POVM F κ) (Bob : Fin k → POVM Bit κ) (lambda : F → Bit) {e K : ℝ}
    (hAway : (𝔼 i : Fin k, 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
      prob ρ (L i v) (B (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)) ≤
        cvyProbeConstant K * e)
    (hPredict : (𝔼 y : Point F m, prob ρ P (B y) (fun w c => w y ≠ c)) ≤
      K * cvyProbeConstant K * e)
    (hGlobal : prob ρ P Q (· ≠ ·) ≤ K * cvyProbeConstant K * e)
    (hZero : (𝔼 i : Fin k, 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
      (fun a c => lambda (a (momentPoint s 0)) ≠ c)) ≤ cvyProbeConstant K * e) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      (𝔼 i : Fin k, prob ρ M (Bob i) (fun a c => a i ≠ c)) ≤
        (21 + 39 * K) * cvyProbeConstant K * e := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let A (i : Fin k) (v : Point F m) := prob ρ (L i v) Q
    (fun a w => lambda (a (momentPoint s 0)) ≠ lambda (w (locations i)))
  let X (i : Fin k) := 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
    prob ρ (L i v) (B (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)
  let Y := 𝔼 y : Point F m, prob ρ P (B y) (fun w c => w y ≠ c)
  let G := prob ρ P Q (· ≠ ·)
  let C := 𝔼 i : Fin k, 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
    (fun a c => lambda (a (momentPoint s 0)) ≠ c)
  have hAi (i : Fin k) : (𝔼 v : Point F m, A i v) ≤ 6 * (X i + Y + G) := by
    refine le_trans ?_ (cvyPointed_whole hρ hq hb (locations i) (L i) B P Q (hL i) hQ)
    exact expect_le_expect fun v _ =>
      cvyPointed_anchor_le hρ (locations i) v (L i v) Q (hL i v) hQ lambda
  have hA : (𝔼 i : Fin k, 𝔼 v : Point F m, A i v) ≤
      6 * cvyProbeConstant K * (1 + 2 * K) * e := by
    calc
      _ ≤ 𝔼 i : Fin k, 6 * (X i + Y + G) := expect_le_expect fun i _ => hAi i
      _ = 6 * ((𝔼 i : Fin k, X i) + Y + G) := by
        rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
          Fintype.expect_const]
      _ ≤ _ := by
        change (𝔼 i : Fin k, X i) ≤ _ at hAway
        change Y ≤ _ at hPredict
        change G ≤ _ at hGlobal
        linarith
  obtain ⟨M, hM, hloss⟩ := cvyCoarsen_projective_bits hρ P Q hP L Bob
    (fun w i => lambda (w (locations i))) (fun _ _ a => lambda (a (momentPoint s 0))) hk
  refine ⟨M, hM, hloss.trans ?_⟩
  change 3 * (G + (𝔼 i : Fin k, 𝔼 v : Point F m, A i v) + C) ≤ _
  exact cvyCoarsening_budget hA hGlobal hZero

end Finish

end Papers.LowTotalDegree.BCSHalting.CVY
