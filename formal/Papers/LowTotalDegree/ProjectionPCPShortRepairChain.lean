module

public import Papers.LowTotalDegree.ProjectionPCPShortOccurrence
public import Papers.LowTotalDegree.TupleVerifierComponents
import Mathlib.Tactic

/-! The repair uses three bipartite experiments at a time. All couplings
and the parity union bound are on the given state. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortRepairChain

open Matrix Cslib.Quantum StrategyMatrix
open ProjectionPCPShortTables ProjectionPCPShortOccurrence
open BCSHalting.RecoveryTripleDesign BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open scoped BigOperators ComplexOrder

variable {J ι κ : Type} [Fintype J] [DecidableEq J]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "RP" => (Point J Bit)
local notation "RW" => (Point J Bit → Bit)

set_option autoImplicit false

variable (ρ : Matrix (ι × κ) (ι × κ) ℂ)

def raw (T : POVM (Fin 4) ι) (B : RP → POVM Bit κ) (p : OrderedPair J Bit)
    (k : Fin 3) : ℝ :=
  MixedBlock.prob ρ T (B (entry p k)) (fun a b => evenTriple a k ≠ b)

def decoded (P : POVM RW ι) (B : RP → POVM Bit κ) (x : RP) : ℝ :=
  MixedBlock.prob ρ P (B x) (fun (f : RW) (b : Bit) => f x ≠ b)

def pair (P : POVM RW ι) (Q : POVM RW κ) : ℝ :=
  MixedBlock.prob ρ P Q (· ≠ ·)

def mixed (T : POVM (Fin 4) ι) (Q : POVM RW κ) (p : OrderedPair J Bit)
    (k : Fin 3) : ℝ :=
  MixedBlock.prob ρ T Q (fun (a : Fin 4) (g : RW) => evenTriple a k ≠ g (entry p k))

theorem forward_chain (hρ : ρ.PosSemidef) (T : POVM (Fin 4) ι) (B : RP → POVM Bit κ)
    (P : POVM RW ι) (Q : POVM RW κ) (p : OrderedPair J Bit) (k : Fin 3) :
    mixed ρ T Q p k ≤ 3 * (raw ρ T B p k + decoded ρ P B (entry p k) + pair ρ P Q) := by
  let read (f : RW) := f (entry p k)
  have hChain := chain3 hρ (mapOutcome (fun a => evenTriple a k) T) (mapOutcome read P)
    (mapOutcome id (B (entry p k))) (mapOutcome read Q)
  simp only [prob_map hρ, id_eq] at hChain
  have hLast : MixedBlock.prob ρ P Q (fun f g => read f ≠ read g) ≤ pair ρ P Q :=
    prob_mono hρ P Q (fun _ _ h e => h (congrArg read e))
  change mixed ρ T Q p k ≤ 3 * (raw ρ T B p k + decoded ρ P B (entry p k) +
    MixedBlock.prob ρ P Q (fun f g => read f ≠ read g)) at hChain
  linarith only [hChain, hLast]

theorem back_chain (hρ : ρ.PosSemidef) (T : POVM (Fin 4) ι) (B : RP → POVM Bit κ)
    (P : POVM RW ι) (Q : POVM RW κ) (p : OrderedPair J Bit) (k : Fin 3) :
    decoded ρ P B (entry p k) ≤ 3 * (pair ρ P Q + mixed ρ T Q p k + raw ρ T B p k) := by
  let read (f : RW) := f (entry p k)
  have hChain := chain3 hρ (mapOutcome read P) (mapOutcome (fun a => evenTriple a k) T)
    (mapOutcome read Q) (mapOutcome id (B (entry p k)))
  simp only [prob_map hρ, id_eq] at hChain
  have hFirst : MixedBlock.prob ρ P Q (fun f g => read f ≠ read g) ≤ pair ρ P Q :=
    prob_mono hρ P Q (fun _ _ h e => h (congrArg read e))
  change decoded ρ P B (entry p k) ≤ 3 * (MixedBlock.prob ρ P Q (fun f g => read f ≠ read g) +
    mixed ρ T Q p k + raw ρ T B p k) at hChain
  linarith only [hChain, hFirst]

theorem supported_target (hρ : ρ.PosSemidef) (T : POVM (Fin 4) ι)
    (Q : POVM RW κ) (p : OrderedPair J Bit)
    (hQ : ∀ w, Q.effect w ≠ 0 → even (block p.val.1 p.val.2) w) :
    mixed ρ T Q p 0 ≤ mixed ρ T Q p 1 + mixed ρ T Q p 2 := by
  classical
  let a (k : Fin 3) (t : Fin 4) (g : RW) := evenTriple t k ≠ g (entry p k)
  refine (Tuple.prob_mono_supported hρ T Q (bad := a 0)
    (worse := fun t g => a 1 t g ∨ a 2 t g) ?_).trans ?_
  · intro t g _ hne hb
    dsimp only [a] at hb ⊢
    have hp := (even_block _ p.property).mp (hQ g hne)
    change g (entry p 0) + g (entry p 1) = g (entry p 2) at hp
    by_contra! hh
    apply hb
    apply add_right_cancel (b := g (entry p 1))
    have h₁ : evenTriple t 1 = g (entry p 1) := hh.1
    have h₂ : evenTriple t 2 = g (entry p 2) := hh.2
    rw [← h₁, ← evenTriple_legal, h₂, ← hp, h₁]
  · exact prob_union_le hρ T Q (fun _ _ h => h)

end Papers.LowTotalDegree.ProjectionPCPShortRepairChain
