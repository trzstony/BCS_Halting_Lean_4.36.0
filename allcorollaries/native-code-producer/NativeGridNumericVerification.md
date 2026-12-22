# Fixed rational grid semidecision: code paths

- NativeGridEnumeration checks primitive-recursive lexicographic natural-coordinate tuples and their exact Fin grid representation.
- NativeGridProgram compiles rational expressions to a postfix stack machine. The machine returns value, certified magnitude bound and certified Lipschitz bound. The proof uses exact signed natural numerator / positive natural denominator codes (no floating-point reasoning).
- NativeGridEffective is a standalone general result: REPred Fails for Nat-coded program plus dimension, and mathematical infeasibility iff a failed grid for the compiled rational expression.
- NativeGridPostfix, NativeGridRightPostfix, NativeGridComplexPostfix provide exact reusable primitive-recursive program constructors, including sums in the actual expression's right-associated order.
- NativeGridNumericResidual and NativeGridNumericFactors implement primitive-recursive natural-indexed matrix operations and disjoint row-major factor coordinates. NativeGridBoardIndex constructs a bijection to the typed factor coordinate cube.
- NativeGridNumericGameDefs, NativeGridNumericGame implement fixed-dimension strategy residual generation on numeric board data. NativeGridNumericCorrespondence checks exact syntax equality to the typed Gram residual when input weight codes are canonical.
- NativeGridLiteralWire / NativeGridLiteralNumericGame implement the concrete row-name indexing, occurrences, weights and score. NativeGridLiteralProgram joins the actual raw generator to the effective finite-grid certificate. The theorem emittedProgram_exact uses pairwise distinct names in each row.
- For actual shared-state-size corollary downstream, add the dimension-preserving literal/numeric transport, fixed strategy ↔ Gram residual zero, compilation computability, and halting nonsemidecidability contradiction. The generic Fails theorem alone is not the corollary.

Use replay_grid_numeric.sh for the focused numeric replay on a pinned prerequisite cache; it rechecks exact same endpoint names with #print axioms. Do not treat a queued or failed log as a successful replay.
