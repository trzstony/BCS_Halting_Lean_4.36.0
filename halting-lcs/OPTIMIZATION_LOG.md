# Mathematical proof simplifications — Halting-LCS.tex

Source snapshot: SHA-256 478436052b094d8e9b2c9aae1acc2e8789551f2856d6902c2587be7d0c18cdb4.

## Verified fragments
- Ceiling multiplicities avoid computing a common denominator: the proof can
  cross multiply into an auxiliary common denominator, while the actual
  enumerator computes each ceiling separately. The checked arithmetic gives
  at most twice the original number of rows and one-half domination of each
  original row mass. Averaging copied-row measurements and transporting game
  soundness are separate obligations.
- A tagged sum of three name families makes slot distinctness independent of
  the equations' coefficients and of zero masks. Preserve occurrences even
  when the visible equations coincide. Final enumeration uses
  `(3M)^k·2^{2k}·2^k = (24M)^k`. A bit-runtime proof still has to bound
  actual index and mask encoding, not merely the number of rows.

- For binary comparison, fix the trace parameter at one in the prior
  comparison-fiber proof. The same operator estimates yield the tighter
  direct cutoff once the two local-test branches are absent. Both the
  unrestricted-value bound and exact affine-projector completeness passed.
- For completeness, write all three reflections as outcomes of one left
  projective measurement. The supported affine marginal replaces the right
  spectral readout by this common family in one step. The operator parity
  then follows from binary affine cancellation, without constructing a
  strategy and later extracting a solution.

## Candidate reuse; not new verification claims
- §9.2 is the binary, comparison-only specialization of the older fixed-fiber
  operator calculation: the field is binary, the fixed trace multiplier is
  one, and the spare coordinate and both local-test branches are unnecessary.
  The fourth moment and scalar `0.9135` cut work before branch averaging.
  Check the row law, exact affine semantics, and compact answer model under
  the explicit list before identifying the games.
- For the exceptional field-size arm of the tracial test, split at the
  earlier absolute field bound. Below it, the new dimension-dependent
  hypothesis bounds field size and number of variables absolutely;
  finite incidence integrality and the old exact zero-loss lemma can
  replace a separate compactness lemma for classical tables.
- A common base gap and the compact four-by-two answer alphabet allow a
  fixed repetition count from the previous uniform repetition proof.
  Applying its answer-count-dependent bound to the old padded answer
  alphabet would not establish a count independent of the input.
- Do not assume the limiting abstract root representation factors through
  the elementary matrix group when importing spectral estimates. Reuse only
  statements that follow from the precise relations proved for the root
  action, or supply the necessary factorization.
- For the final repeated comparison list, the first and third names give
  `(x,h)` and `(y,s)`. The base row's three indices are distinct, so (x,y)
  uniquely determine every original hidden slot. This should identify final
  row occurrences with the binary fiber without a second averaging argument.
  Rounding-created duplicates at the unamplified stage still need averaging.
- The weighted spectral-cut step can reuse a finite threshold law instead
  of carrying an integral through the proof. Commute both weighted sums
  past the finite law first, use the exact relator marginal and the
  commutator estimate, then choose one nonzero cut. The resulting bound
  depends on the weighted budgets, not the number of rows or minimum mass.
- The two special systems already meet the hypotheses of the prior marker
  survival lemma once each error is at most 1/4. That lemma plus the
  weighted mean budget gives the uniform-gap contradiction directly; an
  additional estimate of the trace of the marker is unnecessary.
- The live proof of the 0.9135 comparison bound needs only the fixed fiber.
  State the arithmetic step in correlation coordinates and omit all old
  full-verifier imports. This avoids confusing the two sampling laws.

- The six-rectangle argument can run on the abstract root system directly:
  its proof uses additivity, compatibility commutation, chain commutators,
  and generation. This eliminates a separate factorization through a matrix
  group at that step.
- Treat row replication and final comparison emission as one executable
  suffix. Every order/duplicate obligation can then be audited at the
  suffix boundary; do not infer bit runtime from a row-count inequality.
- For detecting-support uniformity, compare changes in the corner norm before
  squaring. Each residual is a difference of unitaries and has normalized
  corner norm at most two. Thus squaring incurs only a factor four on the
  comparison error, independent of matrix dimension and projection rank.
  Averaging the first directional estimate avoids taking a mean of suprema.
- In the multiplication comparison, a three-term telescope moves only the
  prescribed right factors. This preserves the original corner and avoids
  an unavailable global Frobenius estimate.
- The random-shear proof of the spectral gap can avoid an infinite
  spectral-measure argument. On actual finite word spans, compute the
  character masses on mixed adjacent cutoffs, identify the degree-zero
  event with the genuine finite fixed projection, and pass to the limit
  by strong convergence. This retains the constants 1/9, 18, and 144q.
- Coordinate flags reduce the 10⁻⁴ angle estimate to one actual finite
  permutation orbit. Transport to arbitrary subspaces via a basis
  compatible with the intersection and both subspaces; this keeps the
  projection canonical and removes any separate general-position step.
- Candidate for the auxiliary factor in §7 (not yet checked): its exact
  dimension (q^2+q) is not used downstream; one needs an irreducible
  auxiliary space of growing dimension with the same uniform conjugation
  gap. A direct lower bound on a nontrivial irreducible representation of
  the finite rank-three root group could replace the full projective-point
  orbit count, if cheaper than proving the two-transitive action.
- Candidate for tighter §6.2 constants: within each rectangle all
  collected entries are commuting involutions. Reusing the squared
  displacement inequality gives a square-root rather than linear factor
  in the number of positions. The checked theorems retain the manuscript
  constants.
- The literal tile identities actually have maximum syntactic word
  degree six and the marked polynomial degree two. The checked compiler
  retains the manuscript's eight/sixteen spaces. A direct bound on all
  subexpressions obviates deciding which monomials cancel at a gate.
- Keep separate seed occurrences through the test interpretation and
  aggregate equal words only for the actual full-support distribution.
  The mass-push identity means this aggregation does not alter a
  defect estimate. The conditional mean bound depends only on the
  fixed number of index patterns, not the least coefficient weight.

## Section 8: transport the row geometry independently of the analytic correction

The tracial proof only uses three named stabilizer angles per weak row, one plane/line angle per margin row, and binary-frame covariance of the conditional mean. Isolating these data lets the earlier exact weak-mass and parity proofs apply unchanged to the actual root-generated subgroups. In particular, there is no need for the tracial representation to factor through elementary matrices over the coefficient ring. The pair defect can be tested at a single independent reference pair: equivariance transports that test to all independent pairs, and zero/equal vectors handle all dependent pairs over the binary field.
- For the Section 4 adjoined-label mixture, keep the auxiliary half on
  the set {1,w} at the distinguished pair and on {1} elsewhere.
  A uniform law on the full coefficient registry would give a bound
  that vanishes with the input size. The exact mixture supplies each
  adjoined label mass at least 1/4, even when 1 and w coincide.
- Use the compatible commutation pattern in which the chosen root
  pair is paired with itself. Each signed occurrence still contributes
  to the coefficient frequencies even when the group word cancels.
  This gives positive total load at every pair from a single seed,
  without proving the support of its coefficient law spans the space.
- For the exact sign-to-module bridge the corrected signs are
  determined by evaluation at a single reference coordinate. The
  reference evaluation is bijective onto its root-module code, so
  transfer only that basis and express the other coordinates by the
  actual permutation action; separate finite bases for every sign
  coordinate are unnecessary.

## Step 10: use one maximizing section, and transfer gate identities at the root level

The indexed coefficient maxima need no equicontinuity or common finite support: selecting a maximizing test at each index makes the sequence of full maxima the sequence of those test values. Its limit is one genuine root test after the finite pair index is held constant on an ultrafilter-large set. Constant-pair coefficient sections cover the exact test family, proving the reverse bound. For gate products, equality of the two tracial root images suffices: the root of the formal difference is the identity, so its coefficient endomorphism vanishes. This avoids falsely requiring equality of the two formal polynomials in the free coefficient algebra. The finite ring retains the actual sum of the designated projections, which is necessary to recover a marked corner and hence an accepting computation.

## Physical test support and final transfer

- Bound the five-family discrepancy by the exact half of the full law,
  and each additive discrepancy by twice the number of allowed pairs.
  No normalization by the least positive ticket weight is needed.
- Leave the binary table symbols unchanged during root-code rounding.
  Their expected occurrence budget may be assigned a dummy coefficient
  in the telescope because their actual change is identically zero.
- At a gate, compare the images of the two actual root words on signs.
  Equality of coefficient classes in the ambient algebra is stronger
  than needed; the difference of the two roots already kills the
  difference of the corresponding endomorphisms.
- Detect the marker with z_i(1) itself. The binary table overlap and the
  spare-column chain identity give the equivariant codeword and give
  z_i(w) as its marked action. This eliminates a separate choice of a
  codeword that detects the marker.

## Beginning and selecting the nonhalting countersequence

- Reindex an arbitrary nonzero finite matrix corner to Fin of its
  rank once. The same monoid homomorphism transports every signed
  relator and the distinguished letter while preserving the
  normalized Hilbert--Schmidt distance. There is no need to rebuild
  trace comparison for each test family.
- Convert a chain or commutation raw word into a side difference
  before restricting to block columns. The global squared norms
  agree by right-unitary invariance. This is stronger than comparing
  the two on a small corner by cancellation, which would already
  require control of the output root's leakage.
- In the selected-block argument, the lower bound for the mass
  satisfying the marked condition comes from the range [0,4] and
  mean 1/4-o(1). Use the same weighted penalty sum to select among
  those blocks after removing the exceptional set; each component
  then vanishes without separate choices of blocks.

## Relative estimates and numeric row identity

- Carry the actual vanishing squared marker deficit from the first
  rounding step. A weaker fixed distance lower bound of 1/4 is
  enough to show nonidentity but too weak for the manuscript's next
  selection at squared distance 1/8. The retained deficit can be
  bounded directly by the distance between the original and rounded
  markers, using the triangle inequality and a single square.
- A numeric serializer's rows and names can be matched by two
  equivalences, with row order arbitrary but repeated occurrences
  retained. This allows transporting the POVMs, not only perfect
  operator solutions: pull back the outcome labels together with the
  questions and leave the state unchanged. The comparison soundness
  then requires no assumption about the variable enumeration order.
- Separate the table entry's column discrepancy from its leakage.
  Telescope the finite elementary word using only left multiplication
  by already-unitary factors, then perturb once in squared column
  norm. This does not need the table generators themselves to
  preserve the corner in advance.

## Selected corner with a common polar table

- Extend the fixed selected polar table only on new labels. The
  original polar representatives used for global-to-local energy
  estimates are kept exactly, while independent choices are made on
  the remaining degree-sixteen and binary table labels.
- Convert a corner-unitary word to coordinates once via the
  corner-unitary product law. A right-to-left column telescope then
  bounds the distance between any two positive words by the original
  side difference plus their combined length times the polar error.
  This directly handles zero, additivity, commutation and the
  ordered multiplication identity in the second extension.
- Localize the multiplication-table and unit-identification *side*
  discrepancies as separate cost contributions before establishing
  binary boundary preservation. Removing the last inverse directly
  in a localized raw relator would be circular at this step.
- Charge the binary multiplication-table column energy before selecting the
  corner. Its rank-weighted sum is at most five times the number of fixed
  table patterns times the original test mean. Combining it with the
  mixed-law local penalty in one selection keeps both vanishing without a
  lower bound on the chosen corner's mass. Then use the (1,1) table
  discrepancy for the identity instead of imposing a separate test.
- Avoid comparing quarter-law weights across coordinate bases. After the
  additive rounding, bound every relator in the other basis by the native
  averaged defects, using the two quarter-detecting laws and their
  sixteenth-detecting product. Transfer the vanishing error this way and
  leave the tracial argument on its original basis.
- Use the root-generated subgroup of the actual second quotient. Lift
  the binary table into it by its finite elementary factorization, and
  transport its prescribed permutation action using the same compressed
  table assignment. This avoids asking for an abstract central extension
  to split.

### Freeze the finite root index before comparing the varying test spaces
For an arbitrary ultrafilter section of the finite test lists, freeze only the ordered pair of matrix indices. This coordinate has a fixed finite range; the coefficient still varies over the actual input-dependent space. Its class belongs to the exact first-degree coefficient subspace. Conversely, any coefficient in that subspace has a representative section and can use a constant index pair. This replaces trying to choose a uniform enumeration or compare changing test-set cardinalities, and it preserves the supremum over *all* finite tests.

### Use the native residue field directly in the first code layer
The robustness and honest-legality proofs hold for any field of the
required size and any injective grid, tag, and node placements. Choose
the first field elements in the very power-basis ordering used by the
machine, take the constant coefficient for the required binary readout,
and pad the supplied parity rows with zero rows. This removes an
otherwise unnecessary transport from an abstract Galois field and an
arbitrarily chosen parity basis. The actual finite slot/name enumeration
used by the generic view wrapper still needs its own exact reindexing.

### Route the binary table through a generic subgroup restriction
Use the binary elementary factorization once: if each elementary transvection lands in the chosen diagonal subgroup, the entire binary table does. Then regard the unit and permutation overlap identities as inputs to the subgroup restriction. Separating the three statements makes clear that the finite-code transfer needs the genuine compressed representation, with no choice of an abstract splitting and no extra representation hypothesis.

### Keep one retained fiber through the analytic and finite stages
The marker-detecting selection can pay simultaneously for boundary, chain, table and mixed-generator costs. After selection, express the same fiber by its finite rank-label mask, transport its signs in the same coordinate basis, and normalize by its own trace. The mask and corner basis require no additional selection; the pair-projection and finite-code arguments can consume the same data without a separate minimum-block-mass estimate.

### Preserve occurrence masses until the integer ceiling step
The weighted defect can be expressed on distinct words by summing all
occurrence masses in each fiber. The rounded multiplicities cannot:
the ceiling of a sum need not equal the sum of the ceilings. Carry the
literal occurrence list through both compiler and gadget layout, and
transport only the weighted defect through the support pushforward.
This avoids an unnecessary and, in general, false equality of the two
integer row lists.

### Compose the line readout in the original residue field
For each polynomial monomial and binary coefficient-basis element,
evaluate that basis column at the sampled parameter, multiply by the
sampled field mask, and read its constant residue coefficient. This is
already the exact Hadamard row; no auxiliary dual-basis choice is
needed. The canonical line orientation preserves the same degree
bound by affine polynomial substitution, so this simpler row formula
represents the actual legal subspace in the explicit slot order.

### Reuse the same nullspace computation for legal coordinates and inner checks
To decode an honest view in its computed legal basis, augment the basis
matrix with the desired answer column. In characteristic two, a kernel
vector with last coordinate one is exactly a compatible coefficient
vector. If such a vector exists, at least one computed kernel basis
vector has last bit one; there is no need to enumerate coefficients or
write a second affine solver. The same nullspace program applied to the
legal basis rows produces the parity checks for the inner kernel
instance, by the finite double-orthogonal-complement identity.

### Evaluate the honest input slice as one padded matrix row
The padded interpolation routine at a fixed grid row returns the
interpolant in the column variables for that row. Supplying just the
original answer bits as the first row therefore gives the honest input
polynomial, including off-grid queries. This reuses the native sparse
interpolation proof rather than requiring a separate tensor expansion.

### Dense nested proof names and arithmetic resource transfer (Dec. 21)
For the second robust layer, use the prefix sums of the true auxiliary
table sizes. Wire each local input slot directly to its first-layer name,
including repeated link slots; assign only the new proof symbols to the
new block. This gives the exact namespace cardinality before selecting
the CVY field. Padding every test up to the largest local alphabet is
safe for some abstract reductions, but can change the chosen field and
the exact emitted law, so it is not needed here. The grid and order
estimates also transfer by equality of field orders: proving the same
count bounds twice (once for abstract Galois fields and again for their
native residue representations) adds no mathematical content.

### Ordered curve samplers (Dec. 21)
Use one arithmetic point-evaluation path for both punctured tests.
Only the node list, degree bound, and the link's repeated input half
differ; the underlying Lagrange plus nodal-noise curve and the mask
cross product do not. For the partial branch, remove prescribed
parameter labels before crossing with masks. The removed prefix
contains entire mask blocks, and repeated interpolation addresses
are still distinct ordered slots. This also clarifies why a list
rather than a set is the right semantics for these tests.

### Honest CVY coefficients by field sums (Dec. 21)
A degree-less-than-(q-1) univariate polynomial (f) over
(mathbb F_q) has coefficients
(a_j=-sum_{tinmathbb F_q}t^{q-1-j}f(t)). For the exponent
range here, the term at zero vanishes. Every other monomial sum
vanishes except its exponent-(q-1) term, whose sum is (-1).
In characteristic two this is simply a sum with no outer minus.
This lets the honest comparison answers reuse evaluations already
needed by the test, rather than introduce a second interpolation
routine that constructs coefficient vectors by elimination. Keep
the same coefficient-major residue-bit order in either derivation.

### Normalized laws on occurrences (Dec. 21)
Keep the canonical PMF on the finite occurrence index until after
the weighted comparison has been evaluated. One equality for all
real test costs identifies the resulting pushed-forward PMF. Using
a set of payloads earlier can erase repeated input or curve slots
(and, after the ceiling-copy step, changes row weights).

### Use the actual admission size, not its proof bound (Dec. 21)
A coarse polynomial majorant is sufficient for the time argument,
but it need not be allocated in unary. The actual ambient budget is
(2^{e(2m+2)}) for field-bit width (e) and grid dimension (m);
it is bounded by that same majorant. Likewise, construct an answer's
mask budget from its actual rank plus the fixed overhead, and use
the coarse logarithmic rank bound only to prove polynomial time.
This leaves the admitted enumeration and its order unchanged.

The tight serialized budget does not itself certify an output-sensitive
unary conversion machine: the existing bounded conversion can still
materialize the coarse cap internally. An output-sensitive conversion
proof is needed to remove that intermediate from the extracted machine.

### Make the stable-code interface independent of the chart (Dec. 21)
The replacement and amplification arguments need the law actually emitted
by the compiler to be stable with the stated constant. They do not need
that law to equal the law of one previously chosen presentation. Prove
these properties for the compiler's explicit chart and use that chart
throughout. A field isomorphism alone does not identify arbitrary chosen
grid embeddings or bases. Use the full ambient coefficient dual to define
the honest bit tests; a basis of the evaluation image may have smaller rank.

### Bound the entire root load before choosing a label (Dec. 21)
The normalization estimate uses only the sum of unsigned occurrences in
a root, bounded by the whole word's length. Compare all distinct label
counts to the count over the full projected word once, rather than proving
a separate bound for each of the five families. The two signed versions
are combined before taking an expected cost. The marked label is chosen by
its explicit membership in the adjoined list, whose length is at most two
even when it repeats the unit. These arguments retain the manuscript's
constants 10 and 1/4.

### Use the native tile enumeration throughout (Dec. 21)
The abstract and executable tile compilers may choose different orders.
The finite-model and uniform-separation proofs only need a marked periodic
tiling or its negation. Feed the native prefix's enumeration directly to
both. This removes a global permutation of the tile alphabet and a
dependent transport of all marked coefficients; the bound and input
halting predicate stay exactly the same.

### Complete only the active Fourier alphabet (Dec. 21)
The honest catalogue is built from the keys actually appearing in the
draws. Instead of claiming it enumerates every possible analytic question,
extend an assignment on the active catalogue arbitrarily off that catalogue,
use Fourier stability on the full chart, and restrict the cost equality to
positive-mass words and designated labels. Complete the active alphabet
with its own basis and partial-sum relations. This avoids adding unused
generators or silently changing the numerical weight of those extra rows.

### Define the final game directly on the explicit list (Dec. 21)
The typed emitter alphabet can include dormant questions. The literal
game should instead read the active variable set from the actual rows.
Inject the active names into the typed alphabet by their exact slot
correspondence. The two samplers have identical weights on those names,
and every omitted typed question has weight zero. This makes the final
soundness statement depend only on the returned equations and their list
indices, without an auxiliary bound on unused names.

### Transfer chart stability at the rejection event (Dec. 21)

The native ordinary lines use canonical bases and directions. Pull back
Alice's ordinary-line coefficient answers along the affine parameter
change and reindex Bob's field questions before applying the analytic
corrector. Keep Bob's designated bit POVM and the two-layer legal-view
branch identical. The two rejection events then agree on the same state
and on every actually sampled test; tests that could ask an ordinary
line against a designated bit are absent from the sampler. This route
needs no multiplicative estimate for the change of basis and preserves
the same stability constant.

### Match finite word laws without matching draw indices (Dec. 21)

The producer's list can repeat a spelled word, while the analytic sampler
may use a different finite occurrence type. Equality of expectations for
all word costs, tested in particular on singleton indicators, identifies
the two pushed-forward word laws. This supplies both the validity
transport and the operator loss identity without inventing a bijection
between the two sets of underlying occurrences.

### Transfer the weighted layout before removing dormant names (Dec. 21)
Rename each supported word by an injective map, keep its private gadget
tag attached to the original occurrence, and transport the resulting
weighted layout. Then pull back only the active compact names along
that injection. This avoids trying to invert an encoding on all
machine integers and avoids reorganizing the ceiling-copy weights.

### Share the finite group witness between both positive branches (Dec. 21)
The same unit assignment induced by the finite algebra kills every
positive-weight relator in the actual law. Construct a finite quotient
by restricting the presented-group map to its image, and construct
the operator solution through the regular representation of the same
witness. Neither positive proof needs to repeat the periodic tiling
argument or enumerate a separate list of distinct relators.

### Encode the legal Alice outcome with two bits (Dec. 21)
The parity fixes the third bit of a legal answer, so the referee can
reconstruct it from the first two and the received row. Mapping back
preserves each accepted answer; mapping forward sends any already
accepted answer to itself after decoding. Thus the bound can be
stated for the legal-only game without any extra question or noise
constant, while the soundness argument can keep three-bit POVMs.

### Extend the emitted dense basis rows directly (Dec. 21)

The root model can take the linear span map of the actual dense answer
array. It is enough to show legality on each emitted ambient dual basis
row and that each designated column reads its original label there.
Linearity extends both statements without first identifying the full
runtime table with a separately assembled global linear glue. If using
the glue route instead, equality needs only the outer block and the
inner auxiliary suffixes; the inner input coordinates are already wired
to the outer block.

### Separate occurrence weights from public-question relabeling (Dec. 21)
For the CVY part, the ordered payload map preserves the mass of each
actual draw. Push the typed distribution forward under the numeric
public-question encoding once. Every subsequent cost function, including
any cost computed using the emitted comparison matrix, then follows by
composition. This avoids separate probability calculations for each
readout or Fourier mask, and does not require discarding repeated draws.

### Index occurrences before transporting weights (Dec. 21)
Use the nested sum of the three kernel branches as the source of the
enumeration, then transport through explicit finite sum and product
bijections. For nested tables, encode occurrence keys by prefix sums of
actual inner lengths. This handles repeats and zero-mass occurrences
without quotienting by public questions or needing a separate proof
that these questions are all distinct.

### Transport a view once at each interface (Dec. 21)
Abstract the exact width-preserving name cast and the pullback of a
view along an ordinal equivalence. The pullback preserves the distance
to the legal subspace because it preserves the same legal subspace
and mismatch objective, not because the ambient nearest assignment
was selected again. Prove this transport once, then instantiate it
for the arithmetic field and kernel-view cardinalities.

### Prove the sampler law and legality on the same occurrence index (Dec. 21)
The nested table has a private outer ordinal and a private inner
ordinal. It is simpler to sum over this dependent pair, then relabel
the same pair by its dense prefix-sum key, than to build a second
verifier and prove a comparison of the two scalar test values. The
same index transports the exact slot list, legal answer subspace,
cardinality of names, and the product probability. The CVY point
marginal follows by applying the law to the mean of each ordered
slot list; it does not require a third geometric calculation.

### Registry indices are not a second probability argument
The physical fraction list is a memberwise copy of the root registry, indexed by the same positions. The required transport is therefore a deterministic change of finite index, with equality of mass at each position. Lift the generator identification to signed words, then use functoriality of the pushforward once. This avoids a separate expansion of the completed PMF for the registry chart and, importantly, does not assume positive probability for every newly introduced completion generator. Status: typed transport under strict verification; no shortening of the mathematical theorem or change of weights intended.

### Keep normalization with the verifier's own tickets
Build the Fourier occurrence proof with precisely the probability law used by the comparison model. The exact core expectation at cost one supplies its normalization. Read each ticket in the recorded catalogue order, and then apply the completion law. This avoids comparing two independently normalized PMFs for the same list or selecting model words by their final spelling, a choice that would discard occurrence identity. The generic same-catalogue proof and exact root payload are checked; all-root instantiation is still pending.

### A finite alphabet is an interpretation of the emitted list
For the weighted presentation, use just the names occurring in the marker and the relators. The finite type can be inferred from a concatenation of those lists; the compiler never needs to search for a second presentation or deduplicate weighted rows. Restrict finite witnesses along the inclusion, and extend arbitrary finite-alphabet assignments by identity on unused names for the no-case. A single pushforward from the law on ordinal occurrences gives the rational full-support law on spelled relators, summing the masses of duplicates.

### Corollary continuation — avoid quantifier elimination and program-index blowup
- For the shared-state noncomputable bound, exact real-closed-field feasibility is stronger than needed. For a rational threshold strictly above 0.9135, encode bounded Gram factors on a real cube, with residual zero exactly for a strategy at threshold. An explicit finite rational grid and Lipschitz bound certify infeasibility of a nonhalting output in every dimension below a proposed bound. Compactness proves eventual certificate existence. On positive inputs use halting semidecision itself. Dovetail the two tests to contradict undecidability. This avoids full real-closed-field quantifier elimination; fixed-dimension residual synthesis and effective finite-grid search are still to be checked.
- For ordinary explicit transition-table descriptions, fix one universal partial-recursive interpreter. Only the bit length and time to write its packed table/input data enter the reduction runtime; the interpreter's own execution time is not charged. The interpreter can recover the unique encoded table and input by partial-recursive enumeration rather than a polynomial-time parser. Use a trailing-one bit to preserve all leading/trailing zero bits. This eliminates the possible exponentially large variable Mathlib program index. A formal explicit-table bridge is being checked.

### Avoid charging the source-machine interpreter to the reduction

Fix a single interpreter of explicit transition-table records. Pack the
machine word and input word by appending a final true digit to each before
reading them as binary naturals; the final digit preserves every zero. Pair
the two naturals and prefix the interpreter's one fixed code. The
polynomial-time reduction only writes this input. The interpreter can recover
the unique machine and word by unbounded effective enumeration, then run
the machine: this cost is charged to the computation whose halting is being
encoded, not to the reduction. This replaces a variable structural Gödel
index and avoids needing any polynomial parsing or simulation theorem.
NativeExplicitTableHalting gives the exact compiler and halting equivalence.

### Test bounded state feasibility in one square dimension

For either party with dimension at most D, add a coordinate complement
up to dimension D. Take a block diagonal POVM which agrees with the
original POVM on the original block and outputs one fixed answer on the
complement. Push the original mixed density through the product inclusion
with zero mass on the complement; compression of every joint effect gives
its old effect, so every outcome probability is unchanged. This avoids
purification (which can increase local dimensions) and avoids enumerating
all pairs of dimensions up to D. D = 0 cannot contain a trace-one density.
Lean checks both directions of the exact bounded success equivalence.

### Embed the supported Bob questions rather than requiring all numeric names

The executable board can use every code below a bound, even if very few
appear in the emitted rows. It is unnecessary to rank the exact occurring
names or to assume every numeric question occurs. Embed the original
question type injectively by its canonical code, extend an original POVM
arbitrarily on unused codes via a left inverse, and compare the games by
their common indexed weighted incidence law. All samples stay in the image,
so the score is exactly the same in each direction, with identical state
and local dimensions. This is verified in NativeGridLiteralTransport.

### Bound communicated indices by the generated compact alphabet, not sparse tags

The polynomial compiler may use very large intermediate natural labels.
Compaction changes each active label to its first position in the list
of used names. Hence Bob's actual transmitted index is strictly less
than the length of that list, even on the direct capped serializer; the
list itself has a proved polynomial-time construction. Alice's index is
less than the emitted row count. The maximum of these two counts thus
gives one executable logarithmic width for both binary questions. This
avoids bounding sparse intermediate label values or transmitting
an auxiliary label or hidden sampled slot.

### Separate the weighted conversion from the source of the defect gap

The actual ceiling-copy serializer can be certified against weighted
presentations independently of the halting/tiling construction. Use
occurrence indices of the rational relator list unchanged and the
finite alphabet of names occurring in it or the marker. Canonical
encodings inject that alphabet into the numeric compiler. Exact
weighted-row fidelity then transfers both operator solutions and the
abstract gap on the uniform copied layout to the same executable
compact output. The gadget row budget is max(2L,7) for a relator-length
cap L and one positive marker generator. This is checked by the
standalone NativeWeightedConversion.weighted_conversion endpoint.

### Keep variable-width binary masks by averaging padded fibers

Derive the variable-width comparison game from the padded Fourier bound
by forgetting only trailing mask coordinates. For each fixed question
the projection has constant fiber cardinality, including when its
original width is zero. Restriction of the transpose shift is the
original transpose shift. Pull a strategy back along the resulting
question maps: its expected value is identical because the conditional
mask law is exactly uniform after restriction. Completeness uses the
same reflections evaluated on zero-padded masks, with no change of local
dimension. Thus the padded bound proves the exact original-width
protocol without an extra sampled variable or a loss in the constant.

### Uniform rational duplication need not hide row identities

After clearing denominators, each row of weight w is represented by
exactly denominator times w many row occurrences. Alice may see the
occurrence label. For any strategy on the copied rows, keep its state
and Bob's POVMs fixed. For each original row choose the best Alice POVM
among its copies against those fixed Bob measurements and uniform slot.
The average over the copies is at most this maximum; rows with no
copies have weight zero. Consequently revealing the copy identifier
does not increase the game value. This elementary argument avoids an
extra matrix convexity construction and preserves the literal verifier.

### Weighted CVY resource bounds can ignore weight magnitudes

The native weighted bit-game table stores rational masses directly. Its
number of tests depends on how many coordinates have positive mass,
not on their numerators or denominators. For a resource bound, replace
every weight by the fixed dummy fraction one: this includes every
pointed-coordinate branch. The dummy table need not be a probability
law; all its counts still upper-bound the normalized input table's
counts. The polynomial-time emitter on this constant-size-per-entry
dummy input therefore bounds the number of tests by a polynomial in
the number of bits alone. This separates combinatorial size from the
cost of encoding the probability law.

### Rational certificates for adaptive quantum protocols

For a fixed input and fixed finite local dimension, enumerate the finite
accepted transcript paths, retaining the private verifier seed and the local
history labels (not giving private seed information to the provers). A
strategy's accepted-branch expression is a finite sum of squared norms
of products of local projected unitary matrices. Rephasing one history's
unitary multiplies each branch vector by a scalar phase and leaves every
branch probability unchanged. This permits the Gaussian-rational unitary
density argument up to phase. A shared positive denominator gives an
integer matrix-vector path computation with exact integer threshold
comparison; selecting a strict rational separator avoids any equality
oracle for real amplitudes. The finite table enumeration and arithmetic
certificate equivalence are verified in NativeAdaptiveRE.

### Fixed visible output register without exposing global timing

Use a distinct fresh register for each prover's *local* turn index.
The index equals the length of the local question-answer history, no
global seed or other party's events are needed. Swap the fresh register
into a designated readout coordinate after each gate; conjugate each
history-selected gate between its previous and new local coordinate
frames. Along a transcript the frame changes telescope, preserving the
full branch norm, including on entangled input. The private Kraus labels
remain in the unused coordinates. Splitting out the visible answer and
using an ordinary finite product enumeration makes the answer the
residue of the local basis index modulo the answer alphabet size. These
separate frame, register and packing identities avoid a fresh generic
unitary search for each readout convention. The exact path/dilation, local-history slot identities, and general
instrument-class bridge are checked. NativeFreshRegisterHeterogeneous
handles arbitrary unequal finite local dimensions and normalized mixed
input; NativeAdaptiveInstrumentEquivalence checks both strict-threshold
directions, preserving every feasible threshold.

### Strict threshold: pure column instead of explicit purification

For a normalized mixed initial state rho, factor rho=C C† and write
each transcript probability as a sum of squared norms of the transformed
columns of C. The total input energy is the sum of the squared column
norms, equal to tr(rho)=1. If the weighted mixed score strictly exceeds
a threshold, at least one nonzero column's normalized pure score
strictly exceeds it. This is enough for the RE semidecision direction,
and avoids modifying a party's dimension just to purify the state.
The same branch matrices, including hidden Kraus refinements, are used.
The exact trace/Gram and strict-threshold lemma is checked in
NativeSequentialMixedWitness.mixed_strict_witness.

### Sequential-instrument reverse inclusion

- Keep private Kraus labels in fresh orthogonal memory registers. Prove one refined branch identity then compose it; coarse public projections sum refined amplitudes, and record orthogonality removes all cross terms only at the end. This avoids repeatedly proving partial-trace recurrences at each adaptive node.
- A single local output register is enough for the raw verifier. Move the fresh register into the same readout position using coordinate permutations. The changed frames telescope on each path, and the round counter used to choose the frame is just the length of the prover's own visible history.
- To recognize strict thresholds for an arbitrary mixed state, decompose one Gram factor into columns and select a strict witness. This avoids constructing a purifying prover or carrying an additional global environment through every path.
- Unequal local dimensions can be embedded in a positive common dimension without changing any refined probability. Extend a Kraus instrument by the identity on the complementary subspace only at one default output, and by zero there at every other output.

### Simultaneous questions as independent sequential messages

For a two-prover one-round verifier, serialize the two messages in a
fixed order without giving the second prover the first answer. Its
query routine asks Alice at the empty prefix and Bob at any nonempty
prefix, and both visible questions depend only on the original private
seed. The encoded local tags therefore have exactly empty local
histories for both provers. The accepted paths enumerate the same
finite set of seed/answer occurrences (not just distinct visible
questions). The two local Kraus operators commute across tensor
factors; the ordered product is precisely their tensor product.
Modulo PVMs conjugated by the local history unitaries give their
Born effects. This allows a direct exact bridge between ordinary
one-round value and the general adaptive model, with no reduction
that would leak the first answer or identify duplicate private seeds.
The syntax, polynomial-time routines, path enumeration and local
tensor/Born identity have been checked. The two-way score transport
is assembled from these identities and the fixed-ancilla dilation.

## December 28 revision work (checked in Lean 4.36.0)

- The scalar gap proof does not need new Fourier estimates for 0.9134: the existing
  28-exponent amplification count in the exact occurrence compiler is enough to
  make the repeated value < 1/4,000,000 (and hence its square root ≤ 1/2000).
  The quadratic certificate then excludes correlation ≥ 8268/10000. Preserve
  the quantifier over every fixed k≥k₀ rather than only one chosen k.
- Quadratic presentation: replace corner compression and long forbidden products
  by exposed corner projections and transition conjugates with unique
  extension even when the marker is zero; degree-two products span the
  degree-four space. This may shrink both sampled widths and generator count,
  but the actual finite-table and emitter bridges must use the new indexed spaces.
- The new commuting-promise lower bound can use a parameterized recursion
  theorem with a parallel semidecision (language membership or formal
  certificate that the marker dies). This must be tied to each emitted list,
  not merely a single diagonal counterexample.
- The exact three-bit program syntax recognizes precisely encoded halting pairs
  by computably decoding the preorder representation and applying RE evaluation.
  For malformed strings, strict injectivity lets the generic RE-image lemma
  handle the negative case. Pass original bits plus sentinel to one fixed
  recognizing program; this avoids exponential Nat.Partrec.Code structural
  index expansion.
- A general all-large-repetitions lemma now chooses a single integer threshold
  via the logarithm of the required positive target and the absolute
  exponential decay rate. It specializes to 1/4,000,000 or
  min(1/4,000,000, ε²), serving both 0.9134 and trilinear gap simultaneously.
  The abstract analytic threshold replay passes; the actual repetition theorem
  is discharged by the earlier port, never assumed by public end-to-end claims.
- Affine optimality: a linear functional on the binary algebra can send both
  the unit and the nonzero marker to 1; reducing to a finite scalar search
  proves decidability even for repeated indices. This avoids relying on a
  Gaussian-elimination implementation or on an unproved computational claim.
- The revised small-field classical decoder uses incidence counting for a
  nonzero point-line defect and the exact characterization only at zero
  defect. The two-arm decoder has now been checked against the actual
  previous tracial framework (Lean 4.36.0, three standard axioms), without
  requiring the general literature formulation in fields outside the
  paper's range. The standalone predictable-vector under only 2d+1 ≤ q is supplied
  by the sharper direct argument for arbitrary β below.
- For arbitrary reflections, the row's four squared relation defects
  equal the stated residual and three commutators exactly. Apply the
  finite local normal-closure certificate directly, then retain its mean
  under ceiling copies and occurrence-wise compact-name transport. This
  avoids converting arbitrary reflection tuples to game strategies and
  re-rounding them; the generic compact-array promise is checked.
- Shorten length-four/five group words by introducing actual prefix
  values. The exact finite quotient extension works in either direction;
  the sum-of-three errors gives factor nine after squaring. The raw
  active-name inventory provides a finite alphabet and polynomial
  serialization without inflating an arbitrary Encodable index.
- The unamplified game, arbitrary operator gap and final repeated
  comparison must share one row-fidelity certificate. Certify exact
  weighted occurrence transport before any analytic argument. The
  source-level revised joins reuse the same finite quotient and mean
  separation. These joins now pass the actual revised canonical build.
- **Checked Dec 28:** the standalone predictable-vector lemma requires no
  new beta-dependent minimax argument and no stronger global polynomial
  decoding hypothesis. Use the existing sharp arbitrary-table legal
  predictor with linear defect factor 2^122, then separate the trace score
  for the square roots of its POVM effects to extract a unit vector.
  Taking κ=β/2^122 establishes the exact q≥2d+1 range and arbitrary β
  prediction (explicit table and pointwise maximum). The new
  HaltingLCSRevisedTracialVectorGeneral module passed strict Lean 4.36.0
  replay and both endpoint axiom audits use only the standard three.
- Expose the exact joined-language negative transport in arbitrary
  nonempty finite dimensions as one assignment-gap theorem; the
  finite-subset version used by the local compiler is then a direct
  specialization. The weighted-presentation endpoint also states the
  polynomial-time emitted raw list, exact full-support rational weights,
  and the positive single-generator marker together, on one actual output.
  This stronger statement passed the canonical quadratic core build
  and exact endpoint/dependency audit.

- Separate exact compiled presentation law from generic operator, game,
  and trace backends. The same concrete evidence now proves all of these
  endpoints; the separation prevents accidental use of an unrelated older
  emitter or a second rounding of an arbitrary reflection assignment.

- To recognize the arbitrary-input trace promise, reuse one finite
  ordinary solution-group certificate checker for both trace and Hamming.
  In the reverse direction, the central fixed-point-free marker pairs the
  regular-action points; one representative per pair yields a signed
  permutation action on the antisymmetric pair basis. This supplies an
  exact trace-one witness, excluding every arbitrary-contraction
  trace-small negative input. This avoids enumerating continuous matrices.
- The regular action distance is exactly the inequality indicator of two
  group elements, so the Hamming lower bound gives the whole-equation
  failure fraction for arbitrary finite groups with nonidentity marker.
