# Whole-experiment binary composition for answer reduction

Source: December 17 `main.tex`, Appendix `comp:answer`. This note concerns
its conditional circuit hypothesis, not a construction of the cited
decoupled-describer circuits or composition through recursive compression.

* `TupleComposedBinaryDraw`: given charged routines for the two original
  questions and the succinct source circuit, the executable program searches
  for the field modulus, unpacks one uniform binary draw, prepares the branch's
  actual observations, runs the circuit generator, and checks the submitted
  wires. Only the selected source question routine is called. The source
  circuit is used in every tag; modulus setup is shared with the line routine.
* `TupleComposedBinaryVerifier`: pointwise equality of both observations and
  the decision, exact equality of the full uniform-draw rejection probability,
  and same-state soundness with the original `950 + 5200 K_{600}` constant
  for the composed program.
* `TupleComposedBinaryBudget`: one polynomial upper bound in the supplied
  envelope, simultaneously charging field setup, line arithmetic, question
  and circuit callbacks, the verifier core, and fixed-width packet copies.
  `chargedBinaryDraw_poly_in_source_size` composes that polynomial with a
  polynomial source envelope at the manuscript's parameter `B`.

The cost model here counts the verified binary coefficient operations and
copies and takes the three source callback charges from the hypothesis.
It is not a `MultiTapeTM.ComputableInPolyTime` certificate. A full native
machine formalization still needs an implementation of flat packet parsing
and the counted field/search/core procedures in the chosen machine model
with a proved simulation overhead; a polynomial expression for their
current charge does not by itself supply that certificate.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleComposedBinaryVerifier \
  Papers.LowTotalDegree.TupleComposedBinaryBudget
lake env lean Verification/BCSTupleComposedBinaryAxioms.lean
```
