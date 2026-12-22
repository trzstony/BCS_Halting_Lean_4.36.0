module

public import Papers.LowTotalDegree.ProjectionPCPFirstLineDecode
import Mathlib.Tactic

/-! The genuine mixed-state alternating chain for field check 2:
Alice curve, Bob's tested point, Alice's decoded polynomial, and
Bob's decoded polynomial. No four-way outcome law is assumed. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstCurveChain

open Matrix Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting RecoveryDistance
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFirstLineDecode
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def curveAlice (j : Job F m ℓ) (t : F) (w : Pt) : POVM (Answer F s) ι :=
  S.alice (curveQuestion C j t w)

def innerReject (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) (u : F) : ℝ :=
  MixedBlock.prob S.state (curveAlice C S j t w) (rightPoint S j (innerPoint C j t w u))
    (fun a b => innerAccept C read signs j a u b = false)

/-- Conditional on the actual job and curve coins, polynomial outcomes
are those of the job-only measurements. The displayed inequality
compares three ordinary bipartite events. -/
theorem inner_point_chain (P : Job F m ℓ → POVM (Pt → F) ι)
    (Q : Job F m ℓ → POVM (Pt → F) κ)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Pt) (u : F) :
    let z := innerPoint C j t w u
    MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
      (fun a g => (decodeAnswer a).eval u ≠ g z) ≤
      3 * (innerReject C S read signs j t w u +
        MixedBlock.prob S.state (P j) (rightPoint S j z) (fun f b => f z ≠ b) +
        MixedBlock.prob S.state (P j) (Q j) (fun f g => f ≠ g)) := by
  let z := innerPoint C j t w u
  let a := curveAlice C S j t w
  let b := rightPoint S j z
  let readA (p : Answer F s) := (decodeAnswer p).eval u
  let atZ (g : Pt → F) := g z
  have hChain := chain3 S.positive (mapOutcome readA a) (mapOutcome atZ (P j))
    (mapOutcome id b) (mapOutcome atZ (Q j))
  simp only [prob_map S.positive, id_eq] at hChain
  have hFirst :
      MixedBlock.prob S.state a b (fun p y => readA p ≠ y) ≤
        innerReject C S read signs j t w u := by
    apply prob_mono S.positive
    intro p y hn
    cases ha : innerAccept C read signs j p u y
    · rfl
    · have hp := (curveAccept_iff C read signs j p u y).1 ha
      exact False.elim (hn hp.2.1)
  have hLast : MixedBlock.prob S.state (P j) (Q j) (fun f g => atZ f ≠ atZ g) ≤
      MixedBlock.prob S.state (P j) (Q j) (fun f g => f ≠ g) :=
    prob_mono S.positive _ _ fun _ _ hn he => hn (congrArg atZ he)
  dsimp only
  change MixedBlock.prob S.state a (Q j) (fun p g => readA p ≠ atZ g) ≤
    3 * (innerReject C S read signs j t w u +
      MixedBlock.prob S.state (P j) b (fun f y => atZ f ≠ y) +
      MixedBlock.prob S.state (P j) (Q j) (fun f g => f ≠ g))
  linarith only [hChain, hFirst, hLast]

end Papers.LowTotalDegree.ProjectionPCPFirstCurveChain
