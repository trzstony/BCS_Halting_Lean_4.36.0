# Short-answer hardness: proof correspondence

Source: December 17 manuscript, Section “Hardness of approximation for
games with short answers,” labels `hard:projection`, `hard:xor`, and
`hard:bell`. The pinned Lean 4.36.0 native endpoint passed all 12,047 build jobs.
The manuscript-wide clean build is a separate release check.

1. **CNF and concrete field.** The pinned exact-three-SAT PCP promise is
   carried without duplicating or removing clauses, except the explicit
   empty-input repair outside the nonempty promise. The compiler finds a
   monic irreducible binary modulus in polynomial time at the chosen field
   size. The finite-game proof is instantiated directly on that quotient
   field with its power basis, the chosen nodes, and constant-coefficient
   bit readout. There is no identification with an unrelated basis selected
   for another model of the same finite field.
2. **Projection game and gap.** The outer and inner low-degree steps use
   the checked sharp same-state endpoints. The ordered binary mask
   construction and hidden-slot rows implement the short-answer
   projection predicate. The finite native endpoint has an attained
   deterministic perfect strategy for satisfiable inputs and the
   quantitative entangled gap for inputs on the no side. Alice's answer
   alphabet is Fin 4 and Bob's is binary. Coin branches that produce the
   same pair of questions have one well-defined projection column.
3. **Exact polynomial-time output.** `formulaDraws_perm` enumerates just
   the positive field draws. The six support counts give the actual
   denominators. The raw native names agree with the mathematical
   names on the dot-product queries and both kinds of curves. Literal,
   equality, and witness payloads evaluate on the chosen field and
   coefficient basis. `semanticTickets_perm` reorders the actual hidden
   coins by field draw, preserving every ticket multiplicity. After the
   per-draw check, `compiled_perm_of_local` gives the exact full-ticket
   identity. The native rational table then aggregates weights without
   exposing private branch labels. `emittedIndexed_correct` uses the same
   independently indexed encoder whose logarithmic lengths are bounded
   by `takes_logarithmic_questions`.
4. **XOR game.** The finite projection-game promise is amplified by
   constant repetition. The native compiler generates rational noise
   and folds sign strings modulo their negative, combines duplicate
   question triples, and preserves the exact acceptance expression for
   arbitrary finite-dimensional mixed-state binary POVMs. Honest
   deterministic replies give the classical yes threshold. The entangled
   no threshold comes from the checked Fourier bound and the amplified
   projection gap.
5. **Bell functional and approximation regimes.** The normalized wire is
   rational, has no duplicate question triples, and has coefficient
   ℓ₁ norm one. Flipping one party's outputs shows that the absolute
   correlation value equals twice the XOR win value minus one.
   Native rational cutoff comparison yields the two XOR and two Bell
   estimator reductions, with the strict thresholds in the manuscript.
   The factor-two guarantee for every normalized XOR wire is checked
   independently of choosing a PCP emitter.


## Public Lean endpoints

All names below are in `Papers.LowTotalDegree.ProjectionPCPManuscriptHardness`.

- `exactEmitter` proves exact enumeration for the actual native compiler.
- `indexed_projection_npHard` and `indexed_projection_reduction` cover
  the logarithmic-question projection reduction.
- `xor_npHard` and `bell_npHard` cover the respective promise problems.
- `xor_additive`, `xor_one_sided`, `bell_additive`, and `bell_two_sided`
  give the four approximation reductions.

The focused axiom commands are in
`Verification/ProjectionPCPManuscriptHardnessAxioms.lean`. The proof-value
route walker `Verification/ProjectionPCPProofRouteAudit.lean` checks that
the actual exported results use the native emitter and the cited supporting
lemmas, separately from the whole-project kernel-dependency inventory.
