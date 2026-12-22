module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
public import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize
import Mathlib.Tactic

/-! A disjoint tagging of the question alphabets, followed by impossible
extra outcomes, has the same mixed-state entangled value. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TaggedVerifierValue

open QuantumParallelRepetition
open ThreeVariableVerifierCore (reindex)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def tagged (G : Game X Y A B) : Game (X ⊕ Y) (X ⊕ Y) A B where
  questionWeight
    | .inl x, .inr y => G.questionWeight x y
    | _, _ => 0
  weight_nonneg p q := by
    cases p <;> cases q <;> first | exact G.weight_nonneg _ _ | exact le_rfl
  weight_normalized := by
    simpa only [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, add_zero]
      using G.weight_normalized
  predicate
    | .inl x, .inr y, a, b => G.predicate x y a b
    | _, _, _, _ => false

theorem diagonal_weight_zero (G : Game X Y A B) (q : X ⊕ Y) :
    (tagged G).questionWeight q q = 0 := by cases q <;> rfl

theorem positive_weight_tags (G : Game X Y A B) {p q : X ⊕ Y}
    (h : 0 < (tagged G).questionWeight p q) : ∃ x y, p = .inl x ∧ q = .inr y := by
  cases p <;> cases q
  · exact (lt_irrefl _ h).elim
  · exact ⟨_, _, rfl, rfl⟩
  · exact (lt_irrefl _ h).elim
  · exact (lt_irrefl _ h).elim

def restrict (G : Game X Y A B) (T : Strategy (tagged G)) : Strategy G :=
  reindex G T Sum.inl Sum.inr

theorem restrict_win (G : Game X Y A B) (T : Strategy (tagged G)) :
    (restrict G T).winProbability = T.winProbability := by
  unfold Strategy.winProbability
  simp only [Fintype.sum_sum_type, tagged, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero]; rfl

theorem tagged_value (G : Game X Y A B) [Nonempty X] [Nonempty Y] :
    entangledValue (tagged G) = entangledValue G := by
  classical
  unfold entangledValue
  congr 1
  ext w
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨restrict G T, restrict_win G T⟩
  · rintro ⟨T, rfl⟩
    let x₀ : X := Classical.choice inferInstance
    let y₀ : Y := Classical.choice inferInstance
    let S := reindex (tagged G) T (Sum.elim id fun _ => x₀) (Sum.elim (fun _ => y₀) id)
    exact ⟨S, (restrict_win G S).symm⟩

variable {A' B' : Type} [Fintype A'] [Fintype B']

theorem padded_value (G : Game X Y A B) (H : Game X Y A' B')
    [Nonempty A] [Nonempty B] (ea : A ↪ A') (eb : B ↪ B')
    (hm : H.questionWeight = G.questionWeight)
    (hf : ∀ x y a b, H.predicate x y (ea a) (eb b) = G.predicate x y a b)
    (hg : ∀ x y a b, H.predicate x y a b = true → a ∈ Set.range ea ∧ b ∈ Set.range eb) :
    entangledValue H = entangledValue G := by
  apply le_antisymm
  · apply OutcomeLegalize.value_le (fun _ => Function.invFun ea) (fun _ => Function.invFun eb)
      hm.symm
    intro x y a b _ h
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hg x y a b h
    rwa [Function.leftInverse_invFun ea.injective, Function.leftInverse_invFun eb.injective,
      ← hf]
  · exact OutcomeLegalize.value_le (fun _ => ea) (fun _ => eb) hm
      (fun x y a b _ hp => (hf x y a b).trans hp)

end Papers.LowTotalDegree.BCSHalting.TaggedVerifierValue
