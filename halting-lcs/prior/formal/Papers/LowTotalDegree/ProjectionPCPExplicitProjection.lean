module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Push a finite rational hidden sampler onto deduplicated visible
question alphabets without leaking the sampled coin or the hidden slot. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPExplicitProjection

open Finset QuantumParallelRepetition
open scoped BigOperators

variable {Ω X Y : Type} [Fintype Ω] (questions : Ω → X × Y)

def leftSet : Finset X := by
  classical
  exact univ.image (fun e => (questions e).1)

def rightSet : Finset Y := by
  classical
  exact univ.image (fun e => (questions e).2)

abbrev Left := {x // x ∈ leftSet questions}
abbrev Right := {y // y ∈ rightSet questions}

def packed (e : Ω) : Left questions × Right questions := by
  classical
  exact (⟨(questions e).1, mem_image.mpr ⟨e, mem_univ _, rfl⟩⟩,
    ⟨(questions e).2, mem_image.mpr ⟨e, mem_univ _, rfl⟩⟩)

def namedMass (p : Ω → ℚ) (x : Left questions) (y : Right questions) : ℚ := by
  classical
  exact ∑ e, if packed questions e = (x, y) then p e else 0

theorem namedMass_nonneg (p : Ω → ℚ) (hp : ∀ e, 0 ≤ p e) (x : Left questions)
    (y : Right questions) : 0 ≤ namedMass questions p x y := by
  classical
  unfold namedMass
  exact sum_nonneg (fun e _ => by split <;> first | exact hp e | exact le_rfl)

theorem namedMass_push (p : Ω → ℚ) (f : Left questions → Right questions → ℝ) :
    (∑ x, ∑ y, (namedMass questions p x y : ℝ) * f x y) =
      ∑ e, (p e : ℝ) * f (packed questions e).1 (packed questions e).2 := by
  classical
  rw [← Fintype.sum_prod_type (fun pxy : Left questions × Right questions =>
    (namedMass questions p pxy.1 pxy.2 : ℝ) * f pxy.1 pxy.2)]
  simp only [namedMass, Rat.cast_sum, apply_ite, Rat.cast_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem namedMass_normalized (p : Ω → ℚ) (hp : (∑ e, p e) = 1) :
    (∑ x, ∑ y, (namedMass questions p x y : ℝ)) = 1 := by
  have h := namedMass_push questions p (fun _ _ => 1)
  simpa only [mul_one, ← Rat.cast_sum, hp, Rat.cast_one] using h

variable {A B : Type} [Fintype A] [Fintype B]

/-- A question alphabet is a set of visible labels, not a copy of the
random seed. Repeated visible pairs contribute only to their weight. -/
def asGame (p : Ω → ℚ) (hp : ∀ e, 0 ≤ p e) (hn : (∑ e, p e) = 1)
    (accept : X → Y → A → B → Bool) : Game (Left questions) (Right questions) A B where
  questionWeight x y := namedMass questions p x y
  weight_nonneg x y := by exact_mod_cast namedMass_nonneg questions p hp x y
  weight_normalized := namedMass_normalized questions p hn
  predicate x y := accept x.val y.val

/-- All finite hidden support can be trimmed before forming visible alphabets;
this retains only actually sampled labels, with exact weights. -/
def positiveMassSet (p : Ω → ℚ) : Finset Ω := univ.filter fun e => 0 < p e

abbrev Live (p : Ω → ℚ) := {e // e ∈ positiveMassSet p}

theorem positive_mass_restrict (p : Ω → ℚ) (hp : ∀ e, 0 ≤ p e) (f : Ω → ℝ) :
    (∑ e : Live p, (p e : ℝ) * f e) = ∑ e : Ω, (p e : ℝ) * f e := by
  classical
  let g (e : Ω) := (p e : ℝ) * f e
  have ht : ∀ e, e ∈ positiveMassSet p ↔ 0 < p e := by simp [positiveMassSet]
  change (∑ e : {e // e ∈ positiveMassSet p}, g e) = ∑ e, g e
  rw [← Finset.sum_subtype (positiveMassSet p) (fun _ => Iff.rfl)]
  apply sum_subset (subset_univ _)
  intro e _ hn
  have hz : p e = 0 := le_antisymm (not_lt.mp (fun h => hn ((ht e).mpr h))) (hp e)
  simp [g, hz]

end Papers.LowTotalDegree.ProjectionPCPExplicitProjection

