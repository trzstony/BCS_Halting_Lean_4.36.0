module

public import Papers.LowTotalDegree.ProjectionPCPShortXORInputs
import Mathlib.Tactic

/-! Changing public question names and predicates on mass-zero pairs
changes no value of a strategy. The transport leaves the original state
and Hilbert spaces unchanged. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPSupportGameIso

open QuantumParallelRepetition Finset ProjectionPCPShortXORInputs

variable {X₁ Y₁ X₂ Y₂ A B : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
  [Fintype A] [Fintype B]

structure SupportIso (G : Game X₁ Y₁ A B) (H : Game X₂ Y₂ A B) where
  left : X₁ ≃ X₂
  right : Y₁ ≃ Y₂
  mass : ∀ x y, G.questionWeight x y = H.questionWeight (left x) (right y)
  check : ∀ x y, 0 < G.questionWeight x y → ∀ a b,
    G.predicate x y a b = H.predicate (left x) (right y) a b

variable {G : Game X₁ Y₁ A B} {H : Game X₂ Y₂ A B}

def SupportIso.symm (e : SupportIso G H) : SupportIso H G where
  left := e.left.symm
  right := e.right.symm
  mass x y := by simpa using (e.mass (e.left.symm x) (e.right.symm y)).symm
  check x y hw a b := by
    have hm := e.mass (e.left.symm x) (e.right.symm y)
    have hp : 0 < G.questionWeight (e.left.symm x) (e.right.symm y) := by simpa [hm] using hw
    simpa using (e.check _ _ hp a b).symm

def SupportIso.pullStrategy (e : SupportIso G H) (S : Strategy H) : Strategy G where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := S.aliceMeasurement (e.left x)
  bobMeasurement y := S.bobMeasurement (e.right y)

theorem SupportIso.outcome_pull (e : SupportIso G H) (S : Strategy H)
    (x : X₁) (y : Y₁) (a : A) (b : B) :
    (e.pullStrategy S).outcomeProbability x y a b =
      S.outcomeProbability (e.left x) (e.right y) a b := rfl

theorem SupportIso.win_pull (e : SupportIso G H) (S : Strategy H) :
    (e.pullStrategy S).winProbability = S.winProbability := by
  classical
  unfold Strategy.winProbability
  refine Fintype.sum_equiv e.left _ _ ?_
  intro x
  refine Fintype.sum_equiv e.right _ _ ?_
  intro y
  by_cases hp : 0 < G.questionWeight x y
  · simp only [e.mass x y, e.check x y hp, outcome_pull]
  · have hz : G.questionWeight x y = 0 :=
      le_antisymm (le_of_not_gt hp) (G.weight_nonneg x y)
    have hz' : H.questionWeight (e.left x) (e.right y) = 0 := (e.mass x y).symm.trans hz
    rw [hz, hz', zero_mul, zero_mul]

theorem SupportIso.value_eq (e : SupportIso G H) : entangledValue G = entangledValue H := by
  unfold entangledValue
  congr 1
  ext t
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨e.symm.pullStrategy S, e.symm.win_pull S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨e.pullStrategy S, e.win_pull S⟩

theorem SupportIso.perfect_iff (e : SupportIso G H) : PerfectPolicy G ↔ PerfectPolicy H := by
  have pull {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
      {P : Game U₁ V₁ A B} {Q : Game U₂ V₂ A B} (f : SupportIso P Q) :
      PerfectPolicy Q → PerfectPolicy P := by
    rintro ⟨a, b, h⟩
    refine ⟨a ∘ f.left, b ∘ f.right, ?_⟩
    intro x y hw
    rw [f.check x y hw]
    exact h _ _ ((f.mass x y) ▸ hw)
  exact ⟨pull e.symm, pull e⟩

end Papers.LowTotalDegree.ProjectionPCPSupportGameIso
