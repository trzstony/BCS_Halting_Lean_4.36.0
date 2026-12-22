module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Swapping the roles in a game transposes the question law and predicate.
The same basis-permutation argument as MIPRE/Foundations/Swap.lean at
5926bdff5db621f44682a101007ef2fe3ae8d970 works here for mixed density matrices. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.GameTranspose

open QuantumParallelRepetition Matrix Finset
open scoped Kronecker ComplexOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def transpose (G : Game X Y A B) : Game Y X B A where
  questionWeight y x := G.questionWeight x y
  weight_nonneg y x := G.weight_nonneg x y
  weight_normalized := by rw [sum_comm]; exact G.weight_normalized
  predicate y x b a := G.predicate x y a b

variable {d e : Type} [Fintype d] [Fintype e]

theorem trace_submatrix_self (E : e ≃ d) (M : Matrix d d ℂ) :
    trace (M.submatrix E E) = trace M := by
  unfold trace
  exact E.sum_comp (fun i => M i i)

noncomputable def swapDensity (ρ : DensityMatrix (d × e)) : DensityMatrix (e × d) where
  matrix := ρ.matrix.submatrix (Equiv.prodComm e d) (Equiv.prodComm e d)
  positive := (posSemidef_submatrix_equiv (Equiv.prodComm e d)).mpr ρ.positive
  trace_one := (trace_submatrix_self _ _).trans ρ.trace_one

noncomputable def swap {G : Game X Y A B} (S : Strategy G) : Strategy (transpose G) where
  Alice := S.Bob
  Bob := S.Alice
  alice_fintype := S.bob_fintype
  bob_fintype := S.alice_fintype
  alice_decidableEq := S.bob_decidableEq
  bob_decidableEq := S.alice_decidableEq
  state := swapDensity S.state
  aliceMeasurement := S.bobMeasurement
  bobMeasurement := S.aliceMeasurement

theorem swap_outcome {G : Game X Y A B} (S : Strategy G) (x : X) (y : Y) (a : A) (b : B) :
    (swap S).outcomeProbability y x b a = S.outcomeProbability x y a b := by
  let E := Equiv.prodComm S.Bob S.Alice
  have he : (swap S).jointEffect y x b a = (S.jointEffect x y a b).submatrix E E := by
    ext ⟨j,i⟩ ⟨l,k⟩
    exact mul_comm _ _
  unfold Strategy.outcomeProbability
  rw [he]
  change (trace ((S.state.matrix.submatrix E E) * (S.jointEffect x y a b).submatrix E E)).re = _
  rw [submatrix_mul_equiv, trace_submatrix_self]

theorem swap_win {G : Game X Y A B} (S : Strategy G) :
    (swap S).winProbability = S.winProbability := by
  unfold Strategy.winProbability
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change G.questionWeight x y * _ = G.questionWeight x y * _
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [swap_outcome]
  rfl

theorem transpose_value (G : Game X Y A B) : entangledValue (transpose G) = entangledValue G := by
  unfold entangledValue
  congr 1
  ext w
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨swap S, swap_win S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨swap S, swap_win S⟩

end Papers.LowTotalDegree.BCSHalting.GameTranspose
