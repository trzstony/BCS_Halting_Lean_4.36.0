import CompactAffineTransport
import WireSupportBridge
import Papers.LowTotalDegree.BCSHalting.ComparisonFiberGame
import Mathlib.Tactic

/-! Each supported comparison-fiber incidence and pair of binary masks
has exactly the mass of one entry in the literal emitted list; the
hidden random comparison slot contributes another factor of one third. -/

namespace HaltingLCS.FiberUniformLaw

open Papers.LowTotalDegree.BCSHalting
open QuantumParallelRepetition
open CompactAffineTransport WireSupportBridge
open ComparisonRowSampling ComparisonOperatorCauchy
open scoped BigOperators

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

abbrev IndexedSample (X : Type) (k : ℕ) :=
  Fin 3 × (((Fin k → X) × (Fin k → Fin 3)) ×
    ((Fin (2 * k) → ZMod 2) × (Fin k → ZMod 2)))

def sendSample (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
    {k : ℕ} (a : IndexedSample X k) :
    PositionedRow (Fin k → X) (Fin k → V) (ZMod 2) (2 * k) k :=
  (a.1, (incidencePair D h₃ k a.2.1).val, a.2.2)

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem sendSample_injective (D : BaseGame.Layout X V)
    (h₃ : ∀ x, (D.support x).card = 3) (k : ℕ) :
    Function.Injective (sendSample D h₃ (k := k)) := by
  intro a b h
  apply Prod.ext
  · have hs := congrArg Prod.fst h
    exact hs
  · apply Prod.ext
    · apply (incidenceEquiv D h₃ k).injective
      apply Subtype.ext
      have hs := congrArg (fun z => z.2.1) h
      exact hs
    · have hs := congrArg (fun z => z.2.2) h
      exact hs

theorem repeated_mass_off_support (D : BaseGame.Layout X V) {k : ℕ}
    (xs : Fin k → X) (ys : Fin k → V) (i : Fin k)
    (hi : ys i ∉ D.support (xs i)) :
    (RepeatedAffineData.data (BaseAffineData.data D) k).weight xs ys = 0 := by
  change (∏ t : Fin k, BaseGame.mass D (xs t) (ys t)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [BaseGame.mass, hi])

/-- No positive-mass sample lies outside the image of the literal
incidence tuple, binary masks, and hidden slot. -/
theorem in_range_of_positive_mass (D : BaseGame.Layout X V)
    (h₃ : ∀ x, (D.support x).card = 3) {k : ℕ}
    (a : PositionedRow (Fin k → X) (Fin k → V) (ZMod 2) (2 * k) k)
    (ha : 0 < ComparisonFiberGame.mass (RepeatedAffineData.data (BaseAffineData.data D) k) a) :
    a ∈ Set.range (sendSample D h₃ (k := k)) := by
  have hs : ∀ i, a.2.1.2 i ∈ D.support (a.2.1.1 i) := by
    intro i
    by_contra hi
    have hh := repeated_mass_off_support D a.2.1.1 a.2.1.2 i hi
    simp [ComparisonFiberGame.mass, ComparisonRowSampling.weight, hh] at ha
  obtain ⟨p, hp⟩ := (incidenceEquiv D h₃ k).surjective ⟨a.2.1, hs⟩
  refine ⟨(a.1, p, a.2.2), Prod.ext rfl (Prod.ext ?_ rfl)⟩
  exact congrArg Subtype.val hp

theorem uniform_sample_mass (D : BaseGame.Layout X V)
    (h₃ : ∀ x, (D.support x).card = 3) {k : ℕ} (a : IndexedSample X k) :
    ComparisonFiberGame.mass (RepeatedAffineData.data (BaseAffineData.data D) k)
      (sendSample D h₃ a) = ((3 : ℝ) * (24 * (Fintype.card X : ℝ)) ^ k)⁻¹ := by
  have hm := repeated_mass_at_slots D h₃ a.2.1.1 a.2.1.2
  change ((RepeatedAffineData.data (BaseAffineData.data D) k).weight a.2.1.1
    (fun i => slot D h₃ (a.2.1.1 i) (a.2.1.2 i)) : ℝ) = _ at hm
  unfold ComparisonFiberGame.mass ComparisonRowSampling.weight
  simp only [sendSample, incidencePair]
  rw [hm]
  norm_num [Fintype.card_fun, ZMod.card, Nat.cast_pow, pow_mul]
  have he : (24 : ℝ) * ↑(Fintype.card X) = ((↑(Fintype.card X) * 3) * 2 ^ 2) * 2 := by ring
  rw [he]
  simp only [mul_pow, mul_inv, ← inv_pow, div_eq_mul_inv]
  ring

end HaltingLCS.FiberUniformLaw

#print axioms HaltingLCS.FiberUniformLaw.sendSample_injective
#print axioms HaltingLCS.FiberUniformLaw.in_range_of_positive_mass
#print axioms HaltingLCS.FiberUniformLaw.uniform_sample_mass
