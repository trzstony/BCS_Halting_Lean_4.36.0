import Papers.LowTotalDegree.BCSHalting.UpstreamGame

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.GameEquivTransport
open QuantumParallelRepetition

noncomputable section
variable {X Y A B X' Y' A' B' : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

def povmPull {d : Type} [Fintype d] [DecidableEq d] (e : A ≃ A') (M : POVM A' d) :
    POVM A d where
  effect a := M.effect (e a)
  positive a := M.positive (e a)
  complete := (e.sum_comp M.effect).trans M.complete

def pull (G : Game X Y A B) {H : Game X' Y' A' B'} (S : Strategy H)
    (x : X ≃ X') (y : Y ≃ Y') (a : A ≃ A') (b : B ≃ B') : Strategy G where
  Alice := S.Alice
  Bob := S.Bob
  state := S.state
  aliceMeasurement i := povmPull a (S.aliceMeasurement (x i))
  bobMeasurement j := povmPull b (S.bobMeasurement (y j))

theorem pull_score {G : Game X Y A B} {H : Game X' Y' A' B'}
    (x : X ≃ X') (y : Y ≃ Y') (a : A ≃ A') (b : B ≃ B')
    (hw : ∀ i j, H.questionWeight (x i) (y j) = G.questionWeight i j)
    (hp : ∀ i j s t, H.predicate (x i) (y j) (a s) (b t) = G.predicate i j s t)
    (S : Strategy H) : (pull G S x y a b).winProbability = S.winProbability := by

  unfold Strategy.winProbability
  refine Fintype.sum_equiv x _ _ ?_
  intro i
  refine Fintype.sum_equiv y _ _ ?_
  intro j
  rw [← hw]
  congr 1
  refine Fintype.sum_equiv a _ _ ?_
  intro s
  refine Fintype.sum_equiv b _ _ ?_
  intro t
  rw [← hp]
  rfl

theorem value_eq (G : Game X Y A B) (H : Game X' Y' A' B')
    (x : X ≃ X') (y : Y ≃ Y') (a : A ≃ A') (b : B ≃ B')
    (hw : ∀ i j, H.questionWeight (x i) (y j) = G.questionWeight i j)
    (hp : ∀ i j s t, H.predicate (x i) (y j) (a s) (b t) = G.predicate i j s t) :
    entangledValue G = entangledValue H := by
  unfold entangledValue
  congr 1
  ext z
  constructor
  · rintro ⟨S,rfl⟩
    refine ⟨pull H S x.symm y.symm a.symm b.symm, ?_⟩
    apply pull_score
    · intro i j
      simpa only [x.apply_symm_apply,y.apply_symm_apply] using (hw (x.symm i) (y.symm j)).symm
    · intro i j s t
      simpa only [x.apply_symm_apply,y.apply_symm_apply,a.apply_symm_apply,b.apply_symm_apply]
        using (hp (x.symm i) (y.symm j) (a.symm s) (b.symm t)).symm
  · rintro ⟨S,rfl⟩
    exact ⟨pull G S x y a b, pull_score x y a b hw hp S⟩

end
end HaltingLCS.GameEquivTransport

#print axioms HaltingLCS.GameEquivTransport.value_eq
