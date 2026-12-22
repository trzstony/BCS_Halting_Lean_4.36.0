import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Exact unrestricted value is insensitive to removing zero-mass
questions, or to renaming all questions on the support injectively. -/

namespace HaltingLCS.SupportedQuestionTransport

open QuantumParallelRepetition
open scoped BigOperators

variable {X Y X' Y' A B : Type}
variable [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype A] [Fintype B]

theorem sum_supported {I J : Type} [Fintype I] [Fintype J]
    (e : I ↪ J) (w : J → ℝ) (hz : ∀ j, j ∉ Set.range e → w j = 0) :
    (∑ j, w j) = ∑ i, w (e i) := by
  classical
  calc
    (∑ j, w j) = ∑ j ∈ Finset.univ.map e, w j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hz j
      simpa using hj
    _ = _ := by simp

private def pull {G : Game X' Y' A B} (H : Game X Y A B) (S : Strategy G)
    (x : X → X') (y : Y → Y') : Strategy H where
  Alice := S.Alice
  Bob := S.Bob
  state := S.state
  aliceMeasurement i := S.aliceMeasurement (x i)
  bobMeasurement j := S.bobMeasurement (y j)

private theorem pull_score {G : Game X' Y' A B} {H : Game X Y A B}
    (ex : X ↪ X') (ey : Y ↪ Y')
    (hw : ∀ x y, G.questionWeight (ex x) (ey y) = H.questionWeight x y)
    (hp : ∀ x y a b, G.predicate (ex x) (ey y) a b = H.predicate x y a b)
    (hz : ∀ x y, x ∉ Set.range ex ∨ y ∉ Set.range ey → G.questionWeight x y = 0)
    (S : Strategy G) : (pull H S ex ey).winProbability = S.winProbability := by
  let f (x : X') (y : Y') := G.questionWeight x y *
    ∑ a : A, ∑ b : B, if G.predicate x y a b = true then S.outcomeProbability x y a b else 0
  have hx (x : X') (h : x ∉ Set.range ex) : ∑ y, f x y = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    simp [f, hz x y (Or.inl h)]
  have hy (x : X) (y : Y') (h : y ∉ Set.range ey) : f (ex x) y = 0 := by
    simp [f, hz (ex x) y (Or.inr h)]
  have hs (x : X) (y : Y) : f (ex x) (ey y) = H.questionWeight x y *
      ∑ a : A, ∑ b : B, if H.predicate x y a b = true then
        (pull H S ex ey).outcomeProbability x y a b else 0 := by
    have ho (a : A) (b : B) :
        (pull H S ex ey).outcomeProbability x y a b = S.outcomeProbability (ex x) (ey y) a b := rfl
    simp [f, hw, hp, ho]
  symm
  change (∑ x, ∑ y, f x y) = _
  rw [sum_supported ex _ hx]
  simp_rw [sum_supported ey _ (hy _), hs]
  rfl

/-- Both maps on questions are injective on the original finite alphabets.
The bigger game assigns mass zero to all new question pairs; a strategy
extends by any fallback measurement on the zero-mass points. -/
theorem value_eq_of_zero_extension [Nonempty X] [Nonempty Y]
    (G : Game X' Y' A B) (H : Game X Y A B)
    (ex : X ↪ X') (ey : Y ↪ Y')
    (hw : ∀ x y, G.questionWeight (ex x) (ey y) = H.questionWeight x y)
    (hp : ∀ x y a b, G.predicate (ex x) (ey y) a b = H.predicate x y a b)
    (hz : ∀ x y, x ∉ Set.range ex ∨ y ∉ Set.range ey → G.questionWeight x y = 0) :
    entangledValue G = entangledValue H := by
  classical
  unfold entangledValue
  congr 1
  ext z
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨pull H S ex ey, pull_score ex ey hw hp hz S⟩
  · rintro ⟨S, rfl⟩
    let S' := pull G S (Function.invFun ex) (Function.invFun ey)
    refine ⟨S', (pull_score ex ey hw hp hz S').symm.trans ?_⟩
    have hx := Function.leftInverse_invFun ex.injective
    have hy := Function.leftInverse_invFun ey.injective
    have ho (x : X) (y : Y) (a : A) (b : B) :
        (pull H S' ex ey).outcomeProbability x y a b = S.outcomeProbability x y a b := by
      change S.outcomeProbability (Function.invFun ex (ex x)) (Function.invFun ey (ey y)) a b = _
      rw [hx, hy]
    simp only [Strategy.winProbability, ho]

end HaltingLCS.SupportedQuestionTransport

#print axioms HaltingLCS.SupportedQuestionTransport.value_eq_of_zero_extension
