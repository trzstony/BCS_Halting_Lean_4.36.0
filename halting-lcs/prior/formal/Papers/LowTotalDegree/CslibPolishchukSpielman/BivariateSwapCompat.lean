/-
Copyright (c) 2026 Mayank Rathee, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in ThirdParty/CslibPolishchukSpielman/LICENSE.
Authors: Mayank Rathee, lean-canny contributors, Erik Demaine
Vendored port: import paths and Lean 4.36.0 compatibility were adjusted in this file.
See ThirdParty/CslibPolishchukSpielman/README.md for source provenance.
-/
module

public import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap

/-! The multiplication degree lemma added to BivariateSwap after the pinned checkout. -/

@[expose] public section

namespace Polynomial.Bivariate

open Polynomial
open scoped Polynomial.Bivariate

/-- The inner degrees add when multiplying two nonzero bivariate polynomials over a domain. -/
theorem natDegree_swap_mul {R : Type*} [CommSemiring R] [IsDomain R]
    {p q : R[X][Y]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (swap (p * q)).natDegree = (swap p).natDegree + (swap q).natDegree := by
  rw [map_mul, natDegree_mul ((map_ne_zero_iff swap swap.injective).2 hp)
    ((map_ne_zero_iff swap swap.injective).2 hq)]

end Polynomial.Bivariate
