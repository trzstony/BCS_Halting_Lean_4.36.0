# Cslib Frontier Polishchuk–Spielman proof port

Source: https://github.com/cslib-community/cslib-frontier/tree/c043fc256fe9785c8a6169c95894d64080de28f9. Apache 2.0; original notices are preserved. Upstream was pinned to Lean 4.37.0. This project keeps Lean 4.36.0 and ports only the listed import closure, not the whole package.

- Agreement.lean from CslibFrontier/Foundations/Algebra/Polynomial/PolishchukSpielman.lean, blob 21f11bb5cfae1f44617618000b7d051a32c62d23
- BivariateResultant.lean from CslibFrontier/Foundations/RingTheory/Polynomial/BivariateResultant.lean, blob 89bd0f57313013fd1c6772bdcaa806b8b5a4f350
- FractionRingCoprime.lean from CslibFrontier/Foundations/RingTheory/Polynomial/FractionRingCoprime.lean, blob 9b9bdb2114963eaf0cee04e1957f3cc670258377
- RootCount.lean from CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean, blob 1393eb0ee62a6effd26cd08b1ef87dedc4656205
- PolynomialDegree.lean from CslibFrontier/Foundations/LinearAlgebra/Matrix/PolynomialDegree.lean, blob bc25365578f7b872f385b98527b0f2518b694216
- NatDegree.lean from CslibFrontier/Tactic/NatDegree.lean, blob 3a1a2ab0bdc91c1faa3989b732876279d947cbe9
- BivariateSwapCompat.lean backports the missing natDegree_swap_mul lemma from CslibFrontier/Foundations/Algebra/Polynomial/BivariateSwap.lean, blob cb5c24ea68dd8cf4d054d39bfe4bf15047a5459e.
