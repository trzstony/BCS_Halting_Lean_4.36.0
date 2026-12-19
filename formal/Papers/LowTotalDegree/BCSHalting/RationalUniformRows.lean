module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
import Mathlib.Tactic

/-! Duplicate rows to turn a rational weighted three-variable game into a uniform row experiment. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.RationalVerifierCode

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame Finset

variable {J V : Type} [Fintype J]

def commonDen (C : Code J V) : ℕ := ∏ j, (C.mass j).den

theorem commonDen_pos (C : Code J V) : 0 < commonDen C :=
  Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (C.mass j).den_ne_zero

def multiplicity (C : Code J V) (j : J) : ℕ :=
  (C.mass j).num.toNat * (commonDen C / (C.mass j).den)

theorem multiplicity_cast (C : Code J V) (j : J) :
    (multiplicity C j : ℚ) = commonDen C * C.mass j := by
  have hn : 0 ≤ (C.mass j).num := Rat.num_nonneg.mpr (C.nonneg j)
  have hdiv : (C.mass j).den ∣ commonDen C := Finset.dvd_prod_of_mem _ (mem_univ j)
  have ht := Nat.div_mul_cancel hdiv
  have ht' : ((commonDen C / (C.mass j).den : ℕ) : ℚ) * (C.mass j).den = commonDen C := by
    exact_mod_cast ht
  have hd : ((C.mass j).den : ℚ) ≠ 0 := by exact_mod_cast (C.mass j).den_ne_zero
  have hm : (C.mass j).num / ((C.mass j).den : ℚ) = C.mass j := Rat.num_div_den _
  unfold multiplicity
  rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  calc
    _ = (commonDen C : ℚ) * ((C.mass j).num / ((C.mass j).den : ℚ)) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff hd).2
      calc
        _ = ((C.mass j).num : ℚ) *
            (↑(commonDen C / (C.mass j).den) * ↑(C.mass j).den) := by ring
        _ = _ := by rw [ht']; ring
    _ = _ := by rw [hm]

theorem sum_multiplicity (C : Code J V) : ∑ j, multiplicity C j = commonDen C := by
  have h : (∑ j, (multiplicity C j : ℚ)) = commonDen C := by
    simp only [multiplicity_cast, ← Finset.mul_sum, C.normalized, mul_one]
  exact_mod_cast h

abbrev Ticket (C : Code J V) := Σ j, Fin (multiplicity C j)

theorem ticket_card (C : Code J V) : Fintype.card (Ticket C) = commonDen C := by
  simp [Ticket, Fintype.card_sigma, sum_multiplicity]

/-- A uniform ticket, then a uniform independent slot. The ticket index is never sent. -/
def uniformSampler (C : Code J V) : Sampler (Ticket C × Fin 3) V where
  row p := C.row p.1.1
  slot p := p.2
  mass _ := 1 / ((commonDen C : ℝ) * 3)
  nonneg _ := by positivity
  normalized := by
    simp only [Finset.sum_const, card_univ, Fintype.card_prod, ticket_card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [ne_of_gt (show (0 : ℝ) < commonDen C by exact_mod_cast commonDen_pos C)]
  distinct p := C.distinct p.1.1

/-- Duplication preserves the actual law, predicate, and game, including repeated visible rows. -/
theorem uniformSampler_game [Fintype V] (C : Code J V) :
    ThreeVariableVerifierCore.game (uniformSampler C) =
      ThreeVariableVerifierCore.game (sampler C) := by
  classical
  have h : (ThreeVariableVerifierCore.game (uniformSampler C)).questionWeight =
      (ThreeVariableVerifierCore.game (sampler C)).questionWeight := by
    funext e v
    unfold ThreeVariableVerifierCore.game pushedWeight
    simp only [uniformSampler, sampler, slotMass]
    rw [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    let P := C.row j = e ∧ (C.row j).1 s = v
    let dec : Decidable P := @instDecidableAnd _ _
      (Classical.propDecidable _) (Classical.propDecidable _)
    change (∑ _ : Fin (multiplicity C j), @ite ℝ P dec
      (1 / (↑(commonDen C) * 3)) 0) = @ite ℝ P dec ((C.mass j / 3 : ℚ) : ℝ) 0
    by_cases hcond : P
    · simp only [ite_eq_left hcond, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Rat.cast_div, Rat.cast_ofNat]
      have hm : (multiplicity C j : ℝ) = commonDen C * (C.mass j : ℝ) := by
        exact_mod_cast multiplicity_cast C j
      rw [hm]
      field_simp [ne_of_gt (show (0 : ℝ) < commonDen C by exact_mod_cast commonDen_pos C)]
    · simp only [ite_eq_right hcond, sum_const_zero]
  unfold ThreeVariableVerifierCore.game at h ⊢
  congr

end Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
