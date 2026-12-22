import Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle
import Mathlib.Algebra.CharP.Two

/-! The defining Steinberg relations in a generated target group.
No kernel relation or elementary-matrix factorization is built in. -/

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle

class RootSystem (I A : Type) (G : outParam Type) [Ring A] [Group G] where
  root (i j : I) (hij : i ≠ j) (a : A) : G
  root_zero (i j : I) (hij : i ≠ j) : root i j hij 0 = 1
  root_add (i j : I) (hij : i ≠ j) (a b : A) : root i j hij (a+b) = root i j hij a * root i j hij b
  root_commute (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : A) : Commute (root i j hij a) (root k l hkl b)
  root_chain (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : A) :
    commutator (root i j hij a) (root j k hjk b) = root i k hik (a*b)
  generates : Subgroup.closure {g | ∃ (i j : I) (hij : i ≠ j) (a : A), g = root i j hij a} = ⊤

end HaltingLCS.SpectralRoots
