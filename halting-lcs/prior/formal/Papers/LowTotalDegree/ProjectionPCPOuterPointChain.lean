module

public import Papers.LowTotalDegree.ProjectionPCPFirstCurveBound
public import Papers.LowTotalDegree.TupleVerifierComponents
import Mathlib.Tactic

/-! The actual alternating comparison for check 3. It compares the
same job-decoded inner answer against Bob's outer-point answer, using
the whole-polynomial comparison from the preceding check. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPOuterPointChain

open Polynomial Matrix Finset Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting RecoveryDistance
open ProjectionPCPCurves ProjectionPCPFieldCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged
open ProjectionPCPFirstCurveChain ProjectionPCPFirstCurveCollision ProjectionPCPFirstCurveBound
open ProjectionPCPFieldScore
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Score" => Job F m ℓ → F → Pt → ℝ

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def outerBob (x : Fin m → F) : POVM F κ :=
  S.bob (.inr x)

def outerReject (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) : ℝ :=
  MixedBlock.prob S.state (curveAlice C S j t w) (outerBob S (outerPoint C j t))
    (fun a b => outerAccept C read signs j a b = false)

theorem inner_at_first (j : Job F m ℓ) (t : F) (w : Pt) :
    innerPoint C j t w (C.innerNodes 0) = moment s t := by
  rw [← innerParameters_first C j]
  change point (innerParameters C j) (innerTargets C j t) w
    (innerParameters C j (firstInnerIndex j)) = _
  rw [point_at_node _ (innerParameters_injective C j), innerTargets_first]

theorem outer_point_chain (P : Job F m ℓ → POVM (Pt → F) ι)
    (Q : Job F m ℓ → POVM (Pt → F) κ) (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) :
    MixedBlock.prob S.state (P j) (outerBob S (outerPoint C j t))
      (fun f b => f (moment s t) ≠ b) ≤
      3 * (pairError S P Q j +
        MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
          (fun a g => decodeAnswer a ≠ restricted C j t w g) +
        outerReject C S read signs j t w) := by
  let atZ (g : Pt → F) := g (moment s t)
  let readA (a : Answer F s) := (decodeAnswer a).eval (C.innerNodes 0)
  let A := curveAlice C S j t w
  let B := outerBob S (outerPoint C j t)
  have hChain := chain3 S.positive (mapOutcome atZ (P j)) (mapOutcome readA A)
    (mapOutcome atZ (Q j)) (mapOutcome id B)
  simp only [prob_map S.positive, id_eq] at hChain
  have h₁ : MixedBlock.prob S.state (P j) (Q j) (fun f g => atZ f ≠ atZ g) ≤ pairError S P Q j :=
    prob_mono S.positive _ _ fun _ _ hn he => hn (congrArg atZ he)
  have h₂ : MixedBlock.prob S.state A (Q j) (fun p g => readA p ≠ atZ g) ≤
      MixedBlock.prob S.state A (Q j) (fun a g => decodeAnswer a ≠ restricted C j t w g) := by
    apply Tuple.prob_mono_supported S.positive
    intro p g _ hg hbad he
    have hc : g ∈ code F s s := by
      by_contra hn
      exact hg (hQ j g hn)
    apply hbad
    change (decodeAnswer p).eval (C.innerNodes 0) = g (moment s t)
    rw [he, eval_restricted C hc, inner_at_first C j t w]
  have h₃ : MixedBlock.prob S.state A B (fun p b => readA p ≠ b) ≤
      outerReject C S read signs j t w := by
    apply prob_mono S.positive
    intro p b hn
    cases hb : outerAccept C read signs j p b
    · rfl
    · exact False.elim (hn ((curveAccept_iff C read signs j p (C.innerNodes 0) b).1 hb).2.1)
  change MixedBlock.prob S.state (P j) B (fun f b => atZ f ≠ b) ≤ _
  linarith only [hChain, h₁, h₂, h₃]

end Papers.LowTotalDegree.ProjectionPCPOuterPointChain
