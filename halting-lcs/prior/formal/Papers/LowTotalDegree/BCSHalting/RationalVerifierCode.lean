module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore

/-! Finite three-variable row codes carry rational weights. The checked
variable is a separate uniform slot and its index is not a question. The
question law agrees exactly with the real-valued verifier interpretation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalVerifierCode

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {J V : Type} [Fintype J]

structure Code (J : Type) [Fintype J] (V : Type) where
  row : J → Equation V
  mass : J → ℚ
  nonneg : ∀ j, 0 ≤ mass j
  normalized : ∑ j, mass j = 1
  distinct : ∀ j, Function.Injective (row j).1

def slotMass (C : Code J V) (a : J × Fin 3) : ℚ :=
  C.mass a.1 / 3

theorem slotMass_normalized (C : Code J V) : ∑ a, slotMass C a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [slotMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h (j : J) : (3 : ℚ) * (C.mass j / 3) = C.mass j := by ring
  change (∑ j, (3 : ℚ) * (C.mass j / 3)) = 1
  rw [Finset.sum_congr rfl (fun j _ => h j), C.normalized]

noncomputable def sampler (C : Code J V) : Sampler (J × Fin 3) V where
  row a := C.row a.1
  slot a := a.2
  mass a := slotMass C a
  nonneg a := by exact_mod_cast div_nonneg (C.nonneg a.1) (by norm_num : 0 ≤ (3 : ℚ))
  normalized := by exact_mod_cast slotMass_normalized C
  distinct a := C.distinct a.1

def pairWeight [DecidableEq V] (C : Code J V) (e : Equation V) (v : V) : ℚ :=
  ∑ a : J × Fin 3, if C.row a.1 = e ∧ (C.row a.1).1 a.2 = v then slotMass C a else 0

theorem pairWeight_eq [Fintype V] [DecidableEq V]
    (C : Code J V) (e : Equation V) (v : V) :
    (ThreeVariableVerifierCore.game (sampler C)).questionWeight e v =
      (pairWeight C e v : ℝ) := by
  simp only [ThreeVariableVerifierCore.game, pushedWeight, sampler, pairWeight, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : C.row a.1 = e ∧ (C.row a.1).1 a.2 = v
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Rat.cast_zero]

variable {I I' : Type} [Fintype I] [Fintype I']

/-- A hidden index reordering preserving emitted questions leaves the
actual game unchanged. Neither the index nor a branch tag is observed. -/
theorem game_eq_of_equiv [Fintype V] (S : Sampler I V) (T : Sampler I' V)
    (e : I ≃ I') (hm : ∀ i, S.mass i = T.mass (e i))
    (hr : ∀ i, S.row i = T.row (e i))
    (hv : ∀ i, (S.row i).1 (S.slot i) = (T.row (e i)).1 (T.slot (e i))) :
    ThreeVariableVerifierCore.game S = ThreeVariableVerifierCore.game T := by
  have hw : (ThreeVariableVerifierCore.game S).questionWeight =
      (ThreeVariableVerifierCore.game T).questionWeight := by
    funext a b
    unfold ThreeVariableVerifierCore.game pushedWeight
    apply Fintype.sum_equiv e
    intro i
    have hcond : (S.row i = a ∧ (S.row i).1 (S.slot i) = b) ↔
        (T.row (e i) = a ∧ (T.row (e i)).1 (T.slot (e i)) = b) :=
      and_congr (by rw [hr i]) (by rw [hv i])
    rw [hm i]
    split <;> split <;> tauto
  unfold ThreeVariableVerifierCore.game at hw ⊢
  congr

/-- Combine rational row codes before the uniform slot is chosen. -/
def mix {K L : Type} [Fintype K] [Fintype L]
    (C : Code J V) (A : Code K V) (B : Code L V) (c a b : ℚ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c + a + b = 1) :
    Code (J ⊕ K ⊕ L) V where
  row := Sum.elim C.row (Sum.elim A.row B.row)
  mass := Sum.elim (fun j => c * C.mass j)
    (Sum.elim (fun k => a * A.mass k) (fun l => b * B.mass l))
  nonneg := by
    rintro (i | i | i)
    · exact mul_nonneg hc (C.nonneg i)
    · exact mul_nonneg ha (A.nonneg i)
    · exact mul_nonneg hb (B.nonneg i)
  normalized := by
    simpa [Fintype.sum_sum_type, ← Finset.mul_sum, C.normalized, A.normalized, B.normalized,
      ← add_assoc] using h
  distinct := by
    rintro (i | i | i)
    · exact C.distinct i
    · exact A.distinct i
    · exact B.distinct i

end Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
