module

public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Flatten the two doublings to the `4m`-dimensional operator solution
and apply the EPR strategy to the actual compiled layout. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler

open Matrix BaseGame BaseSpectral BaseSlofstraForward QuantumParallelRepetition

variable {X V C R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]

def Solution.map {D : Layout X V} (A : Solution D R) (F : R →+* S)
    (hStar : ∀ x, F (star x) = star (F x)) : Solution D S where
  val j := F (A.val j)
  reflects j := ⟨by rw [← hStar, (A.reflects j).1],
    by rw [← map_mul, (A.reflects j).2, map_one]⟩
  rowCommute x j hj k hk := (A.rowCommute x j hj k hk).map F
  rowProduct x := by
    let p : ((D.support x : Finset V) : Set V).Pairwise (Function.onFun Commute A.val) :=
      fun j hj k hk _ => A.rowCommute x j hj k hk
    rw [← Finset.map_noncommProd _ _ p F, A.rowProduct]
    cases D.rhs x <;> simp [signedOne]

/-- A common flattening of all row operators preserves products and star.
The cardinality is exactly four times the original local dimension. -/
def flattenFour (m : ℕ) : Blocks (Blocks (M m)) ≃+* M (4 * m) :=
  (Matrix.compRingEquiv (Fin 2) (Fin 2) (M m)).trans <|
    (Matrix.compRingEquiv (Fin 2 × Fin 2) (Fin m) ℂ).trans <|
      Matrix.reindexRingEquiv ℂ
        (((Equiv.prodCongr (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (.refl (Fin m)))).trans
          finProdFinEquiv)

theorem flattenFour_star (m : ℕ) (a : Blocks (Blocks (M m))) :
    flattenFour m (star a) = star (flattenFour m a) := by
  ext i j
  rfl

/-- Interpretation of the signed abstract rows as the manuscript's complex
matrix equations with the central involution assigned to `-I`. -/
def Solution.asOperatorSolution {D : Layout X V} {m : ℕ} (A : Solution D (M m)) :
    OperatorSolution D m where
  reflection := A.val
  selfAdjoint j := (A.reflects j).1
  involutive j := (A.reflects j).2
  rowCommute := A.rowCommute
  rowProduct x := by
    have h := A.rowProduct x
    have he (b : Bool) : signedOne (M m) b = sign b • (1 : M m) := by
      cases b <;> simp [signedOne, sign]
    exact h.trans (he (D.rhs x))

/-- Positive-dimensional input solutions of the linear-plus-conjugacy
presentation give attained success 1 for its explicitly compiled base game. -/
theorem compile_exists_perfect [Fintype X] [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] [Nonempty X] {D : Layout X V} {m : ℕ}
    (hm : 0 < m) (c : C → Conjugacy V) (A : Solution D (M m)) (h : ∀ k, (c k).Holds A.val) :
    ∃ T : Strategy (game (compile D c)), T.winProbability = 1 := by
  let Q := (compiledSolution c A h).map (flattenFour m).toRingHom (flattenFour_star m)
  exact Q.asOperatorSolution.exists_perfect (by omega)

end Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler
