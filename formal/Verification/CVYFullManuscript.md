# CVY stable binary-vector presentations

Source: December 17 revised main.tex, “Stable presentations of binary vector
spaces,” Corollary cvy:full (lines 3470–3853).

## Statement correspondence

The closed endpoint is
Papers.LowTotalDegree.BCSHalting.CVYFullManuscript.binary_stable_presentations.
It chooses three absolute natural numbers before quantifying over every
positive rank k, and constructs a StablePresentation at each k.

- The generator finset is a nonempty set of distinct nonzero members of
  Fin k → ZMod 2.  Its generator subtype is the alphabet of every actual
  signed word in the finite relator set.
- The literal PresentedGroup of those relators is multiplicatively
  equivalent to the additive binary vector space, with each named generator
  sent to its own vector.  The original cleaned relators and all terminal
  additions have the same normal closure.
- The combined generator/relator cardinality is at most (k+1)^a.  Each
  relator has length at most b + c clog₂(k+1), with a, b and c independent
  of k.  This is the claimed polynomial size and logarithmic length.
- Every relator receives strictly positive mass and the finite sum of the
  weights is one.  The construction precedes the matrix-dimension and
  unitary quantifiers, so neither the relator support nor the law depends
  on the input unitaries.
- For every finite nonempty index type D and arbitrary unitary assignment
  on those generators, the output is an exact group representation into
  unitaries on the same D.  The uniform generator mean of squared normalized
  Hilbert–Schmidt distances is bounded by the relator-law mean of squared
  normalized Hilbert–Schmidt defects, with coefficient exactly one.

The source only requires existence of these presentations.  The Lean
construction, like the manuscript, is nonuniform; it does not assert a
polynomial-time algorithm for emitting presentations.

## Checked proof route

1. The actual bit sampler, Fourier-effect measurements, finite
   maximally-entangled trace law, and same-state bit projectors lead to the
   fixed-factor bounded-length estimate in CVYBase.concreteBaseStability.
   Its four-experiment law controls the actual parity, prefix, split and
   uniform-relator branches. The Hamming-layer argument gives an absolute
   uniform-generator constant at height 1729.
2. CVYBaseExactGroup and CVYBasePresentedGroup identify the bounded-length
   group's commuting involutive standard basis. CVYBaseLawSupport and
   CVYBaseCleanAlignment check the actual cleaned law, including its support,
   square relations, total mass, exact subgroup normal closure, and explicit
   resource bounds. CVYBase.concreteClean_baseBound is the resulting closed
   bounded-length input.
3. CVYFullWordWalkExpectation proves that the actual finite history
   sampling has the matrix lazy-walk mean and exact conditional two-word
   defect. CVYFullWalkToSpectral and CVYFullSpectralAveraging supply the
   normalized energy and simultaneous finite-cut bounds. CVYFullRetainedScore,
   CVYFullComplementNormalizedScore and CVYFullRepresentationJoin construct
   actual orthogonal-corner representations and the exact ambient score.
4. CVYFullScoreRecurrence proves the exact coefficient-one recurrence.
   CVYFullCoefficientOne, CVYFullAugmentation and CVYFullBinaryEndToEnd
   implement the terminal sampler, merge duplicate words, move empty
   word mass to a fixed square, preserve every initial relation
   algebraically, and track size/length before applying the actual law.

Three proof choices replace inessential prose choices. The labelled
expander is the library's 120-regular rotation map with gap at least
1/360000; no claim depends on choosing the manuscript's 32 permutations.
The cut integral is represented by an exact finite threshold law, and
the proof takes a finite maximum after fixing the terminal depth, rather
than a global compactness maximum. The depth is a fixed multiple of a
binary ceiling logarithm; this gives the same required terminal contraction
and the stated resource bounds.

## Verification

The native target is
Papers.LowTotalDegree.BCSHalting.CVYFullManuscript.
The focused source audit is Verification/CVYFullManuscriptAudit.lean.
The pinned Lean 4.36.0 native target completed successfully (11,017 jobs;
log: `cvy-full-manuscript-native-cb.log`). The same native artifacts passed
the 62-endpoint axiom audit (`cvy-full-manuscript-axioms-cb.log`); its exact
axiom set is `propext`, `Classical.choice`, and `Quot.sound`. No audited
endpoint depends on sorry. Statement correspondence and the deliberate
proof-route alternatives above are independent of kernel acceptance.
