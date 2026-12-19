# General effective commutator bound

This focused overlay verifies Lemma `lem:sos` (`revision-dec17/main.tex`
1239–1255). It adds seven modules and leaves the existing matrix-group
specializations unchanged.

The literal endpoint is
`Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan.effectiveCommutator_of_propertyT`.
It assumes a discrete property (T) group, a fixed finite generating family,
and an ordinary total computable word-problem decider. There is no need to
supply a Kazhdan constant for the chosen generators. The transport theorem
bounds a test word's displacement by its length times the largest generator
displacement (inverses have equal displacement). If the property (T) witness
has constant κ and L is the sum of chosen test-word lengths, the new constant
κ / (L + 1) works for the specified generators. The intermediate
`effectiveCommutator_of_kazhdan` endpoint is also available if that constant
is given directly.
The output is a computable function of the word and positive rational beta,
returning finitely many true relators and a positive rational epsilon. The
estimate applies to every complex matrix contraction and every unitary
generator tuple satisfying exactly those normalized Hilbert–Schmidt relator
tests. One natural (hence integer) constant C works for every input.

Positive and output rationals are represented by exact finite
numerator/denominator codes. `positive_code_of_rat` proves coverage of
every positive rational. The matrix hypothesis `(1 - Xᴴ * X).PosSemidef`
is the usual operator contraction condition; the second-sided matrix
inequality used internally follows from it (including empty matrix index
types).

## Proof replacement for the Tarski passage

The strict candidate has beta/2 scalar slack. Prove it is a sum of
squares by the checked group-algebra separation and GNS construction.
Apply rational approximation to a candidate with only beta/4 scalar slack,
then use the checked rational order-unit residual construction to absorb
the coefficient error with the remaining beta/4. This supplies a finite
positive-weight Gaussian-rational sum of squares for the original
candidate. Enumerating codes and checking each candidate exactly with the
group word problem therefore terminates. The search is uniform and total
with any computable word decider, not just with a primitive-recursive one.
The search emits the same kind of finite list described in the proof:
all equal-group-element pairs that occur in the uncollected difference,
as their true equality words. Choosing epsilon as beta divided by
`4 * (massBound + 1)` gives the checked perturbation budget. This
changes the search implementation, not the statement or the
commutator estimate.

## Replay

From the BCS goal tree, retaining the existing pinned Lean toolchain and
compiled prerequisite modules:

```sh
bash drafts/c108-general-sos/replay.sh
```

The script compiles only these seven modules with strict settings into its
separate overlay cache (set `BCS_OVERLAY_CACHE` to store it outside the
workspace), then prints the axiom dependencies of the main endpoints. The
native project contains the same source files. From `formal`, run

```sh
lake build Papers.LowTotalDegree.BCSHalting.AbstractSOSPropertyT
lake env lean Verification/AbstractSOSGeneralAxioms.lean
```

No original modules require patching.
