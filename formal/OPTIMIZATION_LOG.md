# Mathematical proof simplifications for the revised `main.tex`

This is a running list of changes to the **mathematical argument**, including
shorter proofs, less restrictive intermediate claims, and places where a
constant might improve. It does not track Lean code or build performance.
It is not a proposal to weaken any theorem.

- **Checked deduction:** the stated change follows from the indicated identities
  or estimates. This does not mean every hypothesis in the surrounding proof
  has already been formalized.
- **Shorter route to test:** a concrete replacement argument, with its remaining
  obligations stated.
- **Open improvement:** a possible stronger theorem or sharper estimate.
  No stronger result is claimed.

## 1. Extract one component from an approximate solution (§6)

1. **Replace center averaging over a continuous unitary group by a finite
   identity.** *Checked deduction.* On a rank class
   `M_m(C) ⊗ I_r`, average conjugation by the diagonal ±1 matrices on
   the first factor, then by the cyclic shifts of its basis. The signs remove
   every off-diagonal entry; the shifts send the remaining diagonal to
   `(Tr(X)/m) I`. Take the independent product of these finite families
   across rank classes. If an internal representative is central in the
   quotient, a coordinatewise choice of a worst commuting unitary bounds
   its distance from this finite average. This gives the same center-lift
   argument without integration over the finite-dimensional unitary groups.
   **Still needed:** ALT internality itself. This only simplifies the passage
   from the internal commutant to its internal center.

2. **Separate the ambient expectation onto the commutant from the
   expectation onto its center.** *Checked deduction, conditional on the
   rank-class model.* In rank-class
   coordinates, the first expectation retains the diagonal blocks and takes
   the normalized partial trace on each multiplicity factor:
   `X_j ↦ (Tr_mult(X_j)/r_j) ⊗ I_{r_j}`. The trace-pairing identity shows
   orthogonality, and block masks commute with this operation. The second
   expectation is the scalar average in item 1. Presenting these maps
   separately makes the support step in (locC) explicit.
   There is no need for a second unitary averaging argument to prove
   contractivity: write (Z=X-E(X)). The identity
   (E(Z^*Z)=E(X^*X)-E(X)^*E(X)), positivity and (E(1)=1) prove
   the exact operator-norm bound. The same calculation works for all
   multiplicities, and the bimodule identity gives corner support
   without estimating an error. **Still needed for the application:**
   reconstruct the rank-class model from the actual approximate
   sequence.

3. **State one weighted-max localization lemma for (locH) and (locP).**
   *Shorter route to test.* For a finite collection of word identities, group
   the chosen worst witnesses by the tested word, give their corner
   contractions independent signs, apply the ambient SOS estimate, and
   average away the cross terms. Replace the words by the polar corner
   products using two-sided error bounds. The distinction between (locH)
   and (locP) is then only the tested substitution, generating family and
   telescoping constants. This removes the duplicated narrative and makes
   clear why the cost is paid per distinct word, not per block.
   **Do not drop:** inverse conjugations, uniformity on each full corner
   unit ball, or the same selected component for both estimates.

4. **Use a single conditional-mean selection inequality.** *Checked
   deduction.* If the bounded detecting score is in `[0,M]` with weighted
   mean at least `a-o(1)`, the mass above a threshold `0<t<a` is at
   least `(a-t)/(M-t)-o(1)`. Remove the exceptional set of vanishing
   mass, and choose a point with total nonnegative error no larger than
   its conditional weighted mean. With `a=1/4, M=4, t=1/8` this
   recovers the manuscript's `1/31-o(1)`. The same statement selects
   all required errors at once and shows that the threshold need not
   be tuned unless a later quantitative estimate uses it.

5. **Prove ergodicity first on bounded real center representatives.**
   *Checked deduction.* The walk estimate makes a real fixed contraction
   scalar. The projection of a sign onto the fixed space is still in
   the closed real coefficient box, by convex averaging of its orbit.
   Therefore the fixed projection sends all signs to scalars, and hence
   sends their closed complex span to scalars by linearity and continuity.
   This avoids approximating an arbitrary unbounded L² vector by
   individually fixed finite-coordinate vectors.

6. **Streamline the use of ALT without conflating finite stages with
   internality.** *Partly checked; removal shortcut is a shorter route to
   test.* Build the nearby reducing tuple by completing each corner with
   its polar, then use orthogonality to add the squared row errors on the
   original space. For peeling, consider replacing the full removal history
   with a maximal admissible removed projection, chosen by minimum
   integer rank of the remainder. The same first-crossing inequality
   must show that a further eligible removal stays admissible.
   **Do not drop:** the exceptional complement, the quantitative escape
   estimates, the Cheeger/Poincaré step, or rank-class reconstruction.

## 2. Correct signs and extract a finite algebra (§7)

7. **Use the constant group for BLR and the germ group only where needed.**
   *Scope clarification and shorter route to test.* Take the projection
   angle, ergodicity, and sign correction on the constant free-ring
   `P = EL_r(A)`. After correction, use component item (2) to upgrade
   constant first-column invariance to the germ first-column stabilizer;
   then use the full germ action for multiplication by gate values.
   The binary orbit is unchanged because the binary matrices are constant.
   This avoids trying to prove a stronger full-germ angle.
   In the angle proof, require complementary movement only for the
   intersection reference set used there (size at most two), not for
   every coordinate subset. A whole-coordinate reference set has no
   complementary root. The restricted movement and constant-to-germ
   correction route are now checked. **Still needed for application:**
   derive the exact local sign action from the original matrix sequence.

8. **Package the finite-list witness argument once.** *Shorter route to
   test.* State a finite transfer lemma: a finite list of operation and
   relation schemas holds eventually if every sequence of available
   arguments has the claimed limiting identity, and if all sequences of
   false statements can be witnessed by an available coordinate witness.
   Apply it to equivalence of near-sign classes, closure, additivity and
   the two gate types. Keep the surviving marked operation as a separate
   existential transfer. This replaces several repetitions of “choose a
   failing gate and a witnessing class.” **Do not drop:** the representative
   defect going uniformly to zero, or uniformity over growing gate lists.

9. **A shorter direct finite witness construction would be more valuable than
   another rounding constant.** *Open improvement.* An explicit stability
   theorem for the full finite system of sign operations could replace the
   detour through the limiting code and minimum-defect representatives.
   It would have to yield exact simultaneous gate laws, four killed
   relations and a nonzero marked endomorphism from the tested approximate
   model. Stability for one fixed gate or one fixed input does not suffice.

## 3. Quantitative soundness, repetition, and recovery (§§8–9)

10. **Use the existing quadratic at a slightly smaller rational cutoff.**
    *Checked deduction, with exactly the same game.* The proof uses
    `q(u) = 2455u² + 3267u − 4378 ≤ 1920τ`, and the existing repetition
    choice gives `τ ≤ 10⁻⁶`. At `u = 8269/10000`,
    `q(u) = 2.12196255 > 1.92`. Since the quadratic is increasing for
    nonnegative `u`, comparison success is at most `0.91345).
    With the existing branch probabilities the total is at most
    `1/200 + (199/200)·0.91345 = 0.91388275`, improving the bound obtained
    in the proof without changing the announced theorem or its recovery
    constant. This is a modest numerical cleanup, not a new gap technique.

11. **Analyze the branch-weight trade-off with the exact rejection vector.**
    *Open improvement.* If the total local-test weight is `α`, the
    present proof can state the two independent bounds
    `p_total ≤ α + (1−α)p_compare(τ)` and recovery loss at most
    `1040B · max{1/(4α), 3/(4(1−α))}` times the actual rejection.
    The second inequality is a worst-case comparison of three weights.
    A sharper result would track the three rejection contributions through
    decoding and bound their coefficients separately. It could improve
    the recovery constant at the same soundness or allow larger local-test
    weights at the same recovery guarantee. Simply lowering `α` does
    not give both improvements.

12. **Keep the value comparison and the original-state recovery separate.**
    *Shorter route to test.* For the numerical comparison bound, use a
    common dilation only if it preserves the entire joint outcome law;
    keep that proof distinct from the projective recovery argument, which
    must keep the original state and local spaces. This avoids carrying
    recovery estimates through the Fourier/fourth-moment calculation
    and avoids dispensing with the genuine same-state projection step.
    The approach must retain Alice's parity constraint and cannot assume
    that Bob's observables commute.

13. **Factor the elementary arithmetic of the gap from the uniform precision
    result.** *Shorter presentation.* For a fixed precision, the normal
    closure certificate search and exact rational ceiling determine
    a concrete positive parameter and repetition count. The existence of
    **one** precision that gives the nonhalting bound for **all** inputs
    is a different, infinitary argument. An explicit uniform precision
    would materially improve the result, but neither computable per-input
    certificate search nor the arithmetic gives it.

## 4. Low-degree and appendix opportunities

14. **Separate true distributional losses from geometric bounds.**
    *Open improvement.* The diagonal-direction conditioning compares two
    actual sampling laws. The last-nonzero-coordinate event shows that a
    uniform density-ratio comparison alone cannot beat its worst-case
    factor. A better soundness constant would need to exploit structure
    of the verifier's error events, not just compare the distributions
    pointwise. This is not a lower bound for the test itself.

15. **Isolate the two uses of the local half-agreement threshold.**
    *Open improvement; also posed by the manuscript.* One use controls
    whether a correction decreases disagreement; the other bounds a
    paired error probability inside a block. To extend the theorem to
    lower fixed relative distance, replace these two uses separately.
    A list-decoding or robust-agreement estimate that replaces only the
    first use is not sufficient.

16. **Separate product variance from decoder rounding in the tensor and
    tuple arguments.** *Shorter route to test.* Use a standalone
    conditional-variance/resampling comparison to pass from the independent
    grid to a single updated coordinate. Combine it with the code's
    distance or robustness only at the end. Check whether this proves a
    linear dependence on the number of directions for the exact test
    and hypotheses; that improvement is open. An axis does not contain
    pairs differing in several coordinates, so the ordinary line-pair
    argument cannot simply be substituted.

17. **Replace the finite spectral threshold integral by a finite average.**
    *Checked deduction about the averaging step.* Sort the distinct
    spectra of the finitely many positive matrices, and choose one
    threshold in each interval between adjacent values, weighted by
    interval length. All threshold projections are constant within each
    interval. This reproduces both the first moment and any simultaneous
    leakage expression that is constant on the joint threshold profiles.
    It does not establish continuous-seed measurable selection or remove
    the need to prove the leakage and word-support estimates in the
    coefficient-one argument.

## 5. Further simplifications found during verification

18. **Split a corner contraction into two corner unitaries without
    choosing a corner basis.** *Checked deduction.* Extend the corner
    contraction by the identity on the orthogonal complement, and split
    that full-space contraction into the average of two unitaries.
    For each complementary unit vector, both summands have norm one
    and their mean is that vector. Equality in the Hilbert-space
    triangle inequality forces each summand to fix it. Both unitaries
    therefore preserve the corner and give the required literal corner
    split; the trace identities are obtained on the original space.

19. **Prove the ALT scalar variance bound by a finite layer-cake
    argument.** *Checked deduction for Hermitian matrices.* Pass to the
    eigenvalue list and subtract a median. The positive and negative
    parts each have support at most half the rank. Apply the cut
    expansion and Cauchy–Schwarz to their level sets separately; the
    two estimates add because the cross term in the energy has the
    favorable sign. The resulting variance coefficient is exactly
    the square of the cut coefficient, so cut coefficient
    `κ′/16` gives `(κ′)^2/256` with no loss from a graph approximation.
    The rank-class reconstruction is a separate step.

20. **Test one occupied column to scale all bounded quotient
    representatives.** *Checked deduction.* A left Frobenius multiplier
    bound tested on the matrix with only one nonzero column is already
    the same bound on every vector. One positive scalar, chosen from the
    uniform multiplier bound of the sequence, therefore makes every
    coordinate a contraction. Apply the two local inequalities after this
    rescaling and then divide by its square. Only the vanishing additive
    slack changes; the Dirichlet coefficient and the selected normalized
    trace are unchanged. This avoids running a separate commutant argument
    for each bound on the representing sequence.

21. **Choose the fixed H polar table once, before selecting a block.**
    *Checked deduction for the polar comparison.* For every block and
    generator, use the same polar for the local Dirichlet form and the
    normalizer test. Charge the sum of its squared right-edit errors,
    divided by block rank, to the local budget. Weighting by the block's
    normalized trace cancels that rank, so the total is bounded by the
    vanishing ambient H-boundary energy. An individual normalized polar
    error is at most the square root of that budget. This removes any
    need to compare two arbitrarily chosen polars, especially when a
    compression has a kernel.

22. **Apply the smoothing depth construction to the reblocked tuple
    itself.** *Checked deduction for the transferred expectation.* The
    original and nearby reblocked tuples agree in the tracial quotient.
    Their completed conjugation action, fixed space, and normalized energy
    therefore agree exactly. Use the existing depth construction on the
    reblocked tuple, whose finite-coordinate powers preserve the block
    rectangles, rather than making a separate telescoping comparison of
    growing powers. This does not dispense with the subsequent
    off-diagonal reconstruction.

23. **Use the assembled class frame directly, including the full
    complementary factor.** *Checked finite-coordinate deduction once
    the class isometries are supplied.* The columns of the class
    isometries are orthonormal because their physical blocks are
    orthogonal. Append a frame for the complementary projection. The
    resulting two-sided rectangular matrix implements the exact
    change of coordinates by conjugation, so there is no separate
    choice and comparison of cardinality-based coordinates. The
    discarded trace is the sum of the rank losses on the retained
    blocks; in the final norm error it appears only through the
    square roots of discarded trace, independent of the number of
    blocks. This does not establish which rectangles belong to the
    same class.

24. **Identify the class expectation by orthogonality, not by computing
    its matrix entries.** *Checked trace criterion for the final ALT
    comparison, given the supported spanning family.* On the retained space, the class algebra has an
    orthogonal basis of physical matrix units: if two units lie in
    different ordered rectangles, the trace pairing vanishes by
    orthogonality of the row or column blocks. For a matrix supported in
    one retained rectangle, every other unit and the complementary
    factor are thus orthogonal to it. If the two blocks are in the same
    class, subtract its single component along the corresponding unit
    `W_ij`, with coefficient
    `tr(W_ij* X) / tr(W_ij* W_ij)` (where `*` denotes adjoint).
    The residual is orthogonal to the entire algebra, so this is exactly
    the conditional expectation. For different classes it is zero.
    This bypasses coordinatewise partial-trace identities and reduces
    the global comparison to a sum of squared rectangle errors, provided
    the local estimates are uniform. It does not supply the class
    relation or the required local estimates.

25. **Prove the forbidden-eigenvalue estimate in only one rectangle
    orientation.** *Checked deduction for the smoothing powers.* The
    averaging map and each of its powers commute with adjoint. If the
    larger-rank block is on the left, take the adjoint of the
    eigenmatrix, apply the estimate with the larger block on the
    right, and take the adjoint of the resulting contraction. Its
    support returns to the original ordered rectangle, and the
    squared Frobenius defect lower bound is unchanged. Thus the
    clipping and local moment estimate need only one orientation;
    the matching argument can still use witnesses in both.

26. **Reduce the local spectral comparison to one vector distance.**
    *Checked estimate for the cleaned rectangles.* If all eigenvalues
    have magnitude at most rho, the operator norm is at most rho.
    If exactly one eigenvalue is within rho of 1 and the others have
    magnitude at most rho, Parseval gives the same rho bound after
    subtracting the rank-one projector onto its unit eigenvector u.
    Replacing that line by the line of a unit vector v costs at most
    2 times the distance between u and v in operator norm, by expanding
    the difference of the two rank-one maps. Normalizing a nonzero polar
    approximation costs at most twice the original vector error divided
    by the original norm. Summing the rectangle errors in squares gives
    the same worst local bound globally; there is no block-count
    factor. The high-line classes and compatible polar frames are now
    supplied by the checked finite reconstruction.

27. **Pass from finite conditional expectations to the tracial
    commutant by comparing their values on the same contractions.**
    If the finite rank expectations and the chosen smoothing powers
    differ by a vanishing normalized Frobenius error uniformly on
    contractions, they have the same value in the tracial Hilbert space.
    The smoothing powers converge there to the fixed-space projection.
    Scaling any bounded representative by a single nonzero scalar gives
    contractions at all coordinates, so linearity extends equality to
    every bounded representative. The internal model then follows by
    applying the rank expectation to representatives of fixed points;
    conversely every bounded sequence in the rank algebras is fixed.
    This avoids a separate approximation argument for arbitrary
    elements of the quotient. The finite comparison is supplied by the
    completed high-class reconstruction, so this step adds no hypothesis
    to the final theorem.

28. **Compare high lines without choosing phases.** For unit vectors
    u and v, the operator norm of the difference of their line
    projections is exactly the norm of the component of v orthogonal
    to u. On a cleaned rectangle the smoothing operator has norm at
    most rho on that orthogonal complement, so the component is at
    most the smoothing residual of v divided by 1 minus rho. This
    replaces phase alignment and separate vector comparisons for
    each composed physical matrix unit. Once the local estimates
    hold, the original-dimension normalization leaves just one
    scalar error tending to zero.

29. **Bound the tensor-code recurrence through its padded dimension.**
    *Checked numerical simplification.* For the least dyadic dimension
    k at least m, the number of halving stages is the ceiling binary
    logarithm of m minus one, and the preceding power is strictly less
    than m. Since 169 is at most 2⁸, the complete scalar recurrence from
    the two-dimensional constant 32 is bounded by 32m⁸ without a
    logarithmic estimate. The two factors of 13 follow directly from
    Bernoulli's bound and k≤2m, rather than expanding the small distance
    defect. The actual grouping and recursive test comparison are
    separate proof obligations.

30. **Search permutation actions instead of arbitrary multiplication tables.**
    *Checked mathematical simplification (marked finite-quotient corollary).*
    A finite quotient gives the left-regular permutation action, so the
    distinguished word moves a point. Conversely, a list of permutations
    satisfying the relators gives a homomorphism of the presented group;
    its finite image is a quotient, and a moved point certifies that the
    word is nontrivial there. Search only the degree and one finite
    permutation per generator, then run the listed words from each point.
    This removes the separate associativity and presentation-certificate
    checks. The same description works uniformly for arbitrary arity.

31. **Normalize after combining the signed XOR masses.**
    *Checked normalization argument (three-player XOR construction).*
    Take the absolute mass of each final signed question coefficient,
    and encode its sign in the winning parity. Dividing by the total
    variation Z scales the bias of every fixed strategy by exactly 1/Z.
    The triangle inequality bounds Z above by the original raw probability
    mass and below by the raw bias of any particular bounded-correlator
    witness. This separates the normalization from the Fourier expansion;
    cancellation must happen before taking absolute values.

32. **Keep the retained-axis fraction in the dyadic bound.**
    *Checked mathematical simplification (tensor-code corollary).*
    Padding from m to k costs exactly m/k in the mean axis loss. The
    distance bound on the sliced table needs no extra factor. Thus the
    sharper intermediate constant is (m/k) times the dyadic constant,
    although the final statement can use 32m⁸. At a four-group stage,
    count the last retained original axis by symmetry after two
    distinct block restrictions. The recursive constant is charged
    once on the remaining half, not separately within each group.

33. **Factor the clipping remainder instead of differentiating.**
    *Checked mathematical simplification (CVY spectral slicing).*
    For the clipping polynomial 2a²−a⁴, its remainder after the
    linear term at a equals (b−a)² times
    2−(b²+2ab+3a²). On the unit interval the last factor lies in
    [−4,2]. The linear coefficient 4a(1−a²) is at most
    4a√(1−a²), giving the desired constant 4 with only arithmetic.
    The same finite threshold realizes the first moment and the
    oriented cross leakage, so no integration limit or separately
    coupled threshold is required.

34. **Use the signed two-point vector in the regular representation.**
    *Checked mathematical construction (commuting separation).*
    In the regular Hilbert space take (δ₁−δⱼ)/√2. The central
    involution acts as minus identity on this vector, and left and
    right actions of each generator agree on it, by centrality of j.
    Alice's joint spectral projectors satisfy the row parity; Bob's
    binary projectors give the matching value on the tested variable.
    This supplies a direct perfect commuting strategy for the literal
    positive-weight wire rather than importing an abstract value theorem.

35. **Use the nonzero difference vector in the ultraproduct converse.**
    *Checked mathematical simplification (ultraproduct obstruction).*
    For approximate unitary representatives use the matrix I−U_J
    as the state vector and take binary Kraus operators (I±U)/2.
    Their adjoint squares sum to identity for any unitary, so successive
    row measurements are exact finite POVMs without rounding.
    In the quotient the Kraus operators become projections, and the wrong
    parity or wrong tested bit annihilates I−J. On large sets the norm
    of I−U_J stays bounded away from zero, so each rejected amplitude
    goes to zero after normalization. The finite question/answer law
    gives near-perfect finite strategies. The argument avoids both
    separate polar rounding and compression to a negative spectral
    subspace.

36. **Use only two line-test estimates for all diagonal comparisons.**
    *Checked mathematical simplification (diagonal corollary).*
    Once the predictor disagreement and prediction of Bob both cost at most
    L = 6Kmδ on the uniform point marginal, the diagonal argument never
    uses how the predictors were obtained. The three remaining comparisons
    follow from the three-check losses, alternating consistency chains, and
    conditional uniformity on each line. This separates the quantum decoder
    proof from a purely fixed-predictor transfer and keeps the exact cap
    min(1,(72+252K)mδ) under any improvement of the line constant.

37. **Take a finite maximum of rounded CVY witnesses at the terminal depth.**
    *Finite-attainment lemma checked; final quantitative assembly pending (CVY).*
    Fix the desired terminal depth n before selecting a maximal score.
    For each j < n and each nonzero-mass threshold profile, take its
    rounded P⊕Q witness. Include the nonnegative Q-only witness.
    These form a finite family with an attained maximum; if all recurrence
    inequalities compare only to these witnesses, its maximum suffices
    throughout. The finite-attainment lemma makes this precise without
    optimizing over a compact space of all representations: its hypothesis
    is a finite family of candidates at the chosen terminal depth. The
    remaining check is that the concrete recurrence supplies this family.

38. **Shorten the reverse diagonal consistency path.**
    *Checked mathematical improvement (diagonal corollary).*
    To compare Alice's prediction P(x) with Bob's line value h(x), take
    P(x), b, a, h(x). The three edge errors are already available: at
    most L for P versus Bob's point answer b, and at most 3δ each for
    the original point comparison and the reverse line check. One
    three-edge inequality gives 3L+18δ, rather than chaining through
    Q(x) and paying twice for a consistency inequality. The original
    forward line uses 6L+9δ. Doubling for whole-line disagreements gives
    the common cap min(1,(36+72K)mδ) on the same state and spaces.
    This preserves the manuscript cap and improves its leading coefficient.

39. **Use quota copies directly as expander vertices.**
    *Checked mathematical simplification (CVY support and sampling).*
    Take the dependent type of quota copies of the original labels, with
    a finite padding tail, as the vertex type of the expander. This avoids
    a separate transport to numbered vertices and keeps each label's mass
    equal to its quota proportion. To prove full support after adding walk
    words, exhibit the all-stay history with a terminal insertion for a
    prescribed original nonempty relator. Push the ticket law forward and
    merge equal words; positivity, word length, and support cardinality
    can be proved on tickets before this pushforward.

40. **Use a field basis only where the trace code needs it.**
    *Mathematical simplification (CVY binary labeling).*
    Identify the additive binary group with the additive group of one
    Galois field using a basis. Transport the trace-character code and
    its bit observations through this one equivalence. The labels,
    ordered group words, and relator sampling can stay in binary vector
    coordinates. This avoids imposing an artificial field multiplication
    on the presented group. The final stability assembly is separate.

41. **Use block medians to lift the fixed-sign argument to bounded functions.**
    *Proposed alternative (weighted expanding partitions).*
    Choose a weighted median of the bounded function on each block. For
    every threshold away from median ties, the threshold of that block
    median is precisely the majority rounding of the original threshold
    set. Apply the minority-mass estimate at each threshold, and integrate.
    Coarea and Cauchy–Schwarz then bound the weighted distance to the
    block-median function directly by the original walk energy and total
    boundary. Since the functions are bounded, this would also prove the
    weighted squared-distance conclusion without first using that a von
    Neumann algebra is generated by its projections. The required
    median/threshold compatibility and integrated bound remain to be checked.

42. **Count the sampled image, rather than the ambient question type.**
    *Checked mathematical counting strategy (short projection verifier).*
    The visible field question type permits arbitrary polynomial
    representatives and is not finite as written. Count the positive-weight
    image of the finite hidden draw instead. Enumerate lines by a base and a
    nonzero direction, then identify equal lines using the canonical key.
    On a sampled inner curve, five field coefficients per coordinate suffice.
    The line and curve round-trip lemmas preserve precisely the original
    visible equality. This avoids both an unnecessary powerset bound and
    any accidental leakage of the private draw index. A polynomial bound
    on the support size does not by itself certify a polynomial-time emitter.

43. **Separate the support witnesses from the quantitative relator estimate.**
    *Checked support argument (CVY bounded-length base law).*
    For each of the four base experiments, characterize its image on the
    finite ticket set by giving a concrete ticket for every relator it
    contributes. Discard freely trivial words only after pushing forward
    the joint ticket law. The support comparison is then a union of four
    image equalities and positivity of the corresponding ticket weights;
    it does not require estimating any probability below by a common
    constant. In particular, all generator squares survive, so the
    cleaned law keeps the involution relations needed by the character
    step. The identification of the cleaned presentation and its final
    coefficient-one stability are separate from this support argument.

44. **Choose the CVY terminal depth before maximizing the score.**
    *Precise checked replacement in coefficient-one stability.*
    Select one actual representation for each Boolean cut profile at each depth
    before the terminal time. The maximum over those finitely many attained
    scores suffices for the same recurrence and terminal inequality. This
    avoids a global compactness argument or measurable selection while
    retaining the exact original-space coefficient one.

45. **Use the expander on the quota type directly.**
    *Checked construction for the actual CVY relator law.*
    Use a dependent sum of ceiling-numbered label copies and a finite padding
    tail as the vertex type. The library rotation map already works on this
    type, so there is no separate transport into Fin N. A single all-stay
    history and one final insertion prove that every old nonempty relator
    occurs. Push forward the finite ticket law, merge equal words, and move
    empty-word mass to a square; the defect can only increase.

46. **Transport character coordinates without changing the presentation.**
    *Checked binary-vector bridge in coefficient-one stability.*
    Use a basis of GaloisField 2 k to identify its additive group with
    Fin k → ZMod 2 only when applying the trace-character proof. Transport
    the representations through this additive equivalence. The actual
    generator labels, signed relators, weights, and squared distances remain
    the literal binary-coordinate ones.

47. **Turn the block-median coarea step into a finite threshold sum.**
    *Detailed mathematical alternative to entry 41; not yet Lean-checked.*
    For a real function with values in [-1,1], choose a weighted median
    on every block (choose any number in that interval on zero-mass blocks).
    At any threshold t strictly below its median, the block has at least
    half its mass above t; above its median at most half its mass is above t.
    Thus thresholding each median attains the minority mismatch at every
    threshold, including the cases of ties in mass. Split [-1,1] at the
    finitely many function values and medians. On each open interval use
    one threshold, with weight equal to the interval length. Total
    threshold mismatch is exactly the weighted L¹ distance to the
    block-median function. For a symmetric law w, the same finite threshold
    sum of directed cut boundaries is (1/2) Σₓᵧ wₓᵧ |f(x)-f(y)|.
    If w has total mass 1 and E is (1/2) Σₓᵧ wₓᵧ(f(x)-f(y))²,
    Cauchy–Schwarz bounds this term by √(E/2). Integrating the existing
    minority estimate therefore gives
    L¹ distance ≤ 2μ(exceptional) + (√(E/2) + 2B)/c, where c
    is the uniform block expansion constant and B the sum of directed
    block boundaries. Squared L² distance is at most twice this L¹ distance.
    This would furnish a bounded real approximation directly at each finite
    index, without generating a von Neumann algebra by projections.
    It does not replace the construction of the abstract completed algebra
    or prove its closure.

48. **Use only the variable support of the incoming formula.**
    *Checked mathematical transport (projection hardness).*
    Replace numerical variable names by the finite subtype of actually
    used variables; a spare fallback symbol totalizes the map and never
    labels a literal. Keep the clause list intact, including all repeats.
    Restrict an assignment to those variables in one direction, and
    extend it arbitrarily outside the used set in the other. Each
    original clause evaluates identically under its transported
    assignment, so the entire distribution of attainable rejection
    counts, hence the exact minimum unsatisfiability, is preserved.
    The number of relevant names is bounded by the original encoded
    input length, even when the maximum numerical name is enormous.
    This bound controls the grid placement without converting large
    numerical labels into a long unary ambient index. The native
    compiler still has to implement the enumeration of names and tickets.

49. **Average by block rather than integrate threshold majorities.**
    *Checked finite mathematical alternative to entry 47.*
    On every positive-mass good block take the conditional mean. The
    held-walk Poincaré estimate bounds that block's weighted variance
    by its held energy and its exit cost. Sum over the blocks and
    Cauchy–Schwarz the square-root terms using the original block
    masses, whose sum is at most one. For real inputs bounded in
    [-1,1], the resulting squared error is at most exceptional mass
    + (√(2E)+4B)/c (using the checked convention for held energy,
    directed boundary sum B, and expansion c). This gives literal
    block-constant values with the same uniform bound, avoids threshold
    integration, and can be applied to the real and imaginary parts.
    The separate identification of the completed fixed algebra needs
    the representative and spectral-limit arguments.

50. **Encode a sampled curve by its leading noise coefficient.**
    *Mathematical coding and scalar evaluation checked; runtime composition ongoing.*
    With the job and sampled parameter fixed, the nodal polynomial is
    monic of degree p (the number of interpolation nodes), while the
    fixed interpolant has degree below p. In every coordinate of the
    actual visible curve, the coefficient of T^p is therefore exactly
    the sampled noise coordinate. Encode the curve by this coefficient
    vector together with the existing job and parameter. This is an
    injective encoding on the actual sampled question support because
    these data reconstruct the entire curve. It preserves the identity
    of Alice's checks 2 and 3 without sending a branch tag or private
    coin. To compute Bob's field points, evaluate the scalar interpolant
    and nodal polynomial only at the required evaluation parameters;
    a full coefficient expansion is unnecessary. The compiler still
    needs exact field evaluation and the key-equivalence proof.

51. **Prove equality of games after forgetting private sampling tickets.**
    *Checked mathematical reduction; exact emitter composition ongoing
    (projection hardness).* For each hidden sampling outcome, retain only
    the visible question pair and add its probability to that pair's
    weight. The four-entry Boolean projection column is already a
    function of the visible pair on the support; it can be carried with
    the pair without splitting any question or changing either player's
    information. In the acceptance sum, all outcomes with that same
    pair now multiply exactly the same Born probability for each answer.
    Regrouping gives equality for each strategy on its original state,
    before taking any supremum. It therefore transfers both attained
    perfection and the no-case bound with no loss, even when several
    branches produce the same pair. This removes a separate strategy
    analysis for each branch after the exact sampler identity is proved.
    The step would be invalid if the predicate or either player's
    question label depended on an unobserved branch choice.

52. **Prove orbit-law consistency as equality of cylinders, before
    taking their masses (§7).** *Checked deduction.* Represent the
    Boolean algebra faithfully by sets of prime ideals. Each finite
    Boolean pattern evaluation is then the literal inverse image of
    its cylinder under the symbolic bit sequence of translates.
    Enlarging a finite coordinate set leaves that cylinder unchanged,
    so the corresponding Boolean elements agree before any measure is
    used. Distinct patterns remain disjoint; finite additivity and
    Kolmogorov consistency give the orbit law without a separate
    fiber-sum computation for every restriction. This does not put a
    measure on the prime-ideal space. The pullback extends from
    cylinders by Hamming completeness, so neither step requires
    choosing simultaneous measurable representatives for all events.

53. **Separate two exact codewords using a single orbit (§7).**
    *Checked deduction.* Take the symmetric difference of the two
    Boolean events. The exact code equations are homogeneous in the
    sign group, so this difference is still an exact codeword. Its
    Hamming distance from the positive constant sign is precisely
    the distance between the original codewords, both globally and
    after applying any prescribed transport. Apply the orbit-factor
    argument to this one sign. The Hamming isometry preserves the
    code equations and distances, so there is no need to build a
    joint spatial realization of the two separate orbits.

54. **Bound question length by indexing the final visible support.**
    *Checked mathematical transport (projection hardness).* In each
    role separately, replace a supported question by its first row
    index in the explicit weighted table. Two old questions are
    equal exactly when their new indices are equal; each new index
    recovers its original label from the table. Thus this is a
    bijective relabeling on each visible support, with every
    probability and projection column unchanged. An M-row table
    uses labels below M, so the polynomial row bound gives
    logarithmic question length without a separate length estimate
    for every field, curve, and mask packet. A joint index for
    the two roles would not give the same information to each player.

55. **Apply the projection proof directly to the field the compiler constructs.**
    *Checked mathematical transport (projection hardness).* The
    finite-gap and perfect-play arguments require an injective grid,
    distinct interpolation nodes, a binary basis, a linear readout
    sending 1 to 1, and the field-size bounds. They do not require
    particular choices of these data. Instantiate them directly on
    the quotient by the irreducible binary polynomial found by the
    compiler, with its power basis and constant-coefficient readout.
    This removes any need to prove that the generator, arbitrary
    basis, and labels in a separately chosen finite-field model are
    compatible with the compiled model. The uniform machine still
    has to emit the exact tickets for that quotient-field model.

56. **Reindex the sampling law by its coarse field draw.**
    *Checked finite-sum identity (projection hardness).* Group the
    hidden coins first by the outer job and its field draw, then by the
    remaining test or repair choices. The permitted first draws are
    exactly those of positive mass; the discarded draws have no hidden
    coins above them. This lets a single counting identity compare the
    two samplers (apply it to the indicator of each output ticket).
    Unlike equality of supports, equality of these counts preserves
    repeated tickets and hence the probability of each question pair.
    The grouping does not disclose the hidden branch to the players;
    the projection column must still descend to the visible questions
    as in entry 51.

57. **Use the Cook–Levin index encoding budget at powers of two.**
    *Checked resource argument and exact source semantics (answer reduction).*
    The stronger hypothesis
    on binary digit count in the reusable Cook–Levin proof is only used
    to bound the initialization overhead and to fit the input tape in
    the tableau. The manuscript uses the ceiling of log₂ n. These
    differ by one bit exactly at powers of two. Keep the original n,
    time T, answer alphabet, and accepted relation. Since the digit
    count is at most ⌈log₂ n⌉+1, the self-delimiting index encoding
    costs at most 2T+5. For T≥2 this fits the existing tableau span;
    for the smallest T handle the possible indices directly. Absorb
    the few extra symbols into the unchanged initialization budget
    using the fixed overhead of the description encoding. This avoids
    reindexing or increasing the time limit, either of which would
    change the theorem's objects. The revised inequalities and their
    transfer to the padded circuit preserve acceptance at the original T.

58. **Use a singular-value cutoff to realize a bounded quotient as
    a concrete operator algebra.** *Shorter route to test; optional
    representation for §6.* Let T commute with right multiplication
    on the tracial L² completion and put ξ = T1, M = ‖T‖ > 0.
    Approximate ξ within ε by a bounded matrix class x, and let p be
    the coordinatewise spectral projection of |x| for values above 2M.
    Then 2M‖p‖₂ ≤ ‖xp‖₂, while ‖ξp‖₂ = ‖Tp‖₂ ≤ M‖p‖₂.
    Contractivity of right multiplication by p yields ‖xp‖₂ ≤ 2ε.
    The representative x(1−p) is bounded by 2M pointwise and is within
    3ε of ξ. A geometric ultrafilter diagonal closes that fixed ball;
    density then identifies T with left multiplication by ξ. This
    gives the commutant description without invoking Kaplansky density
    or assuming that the quotient already has an ambient weak-operator
    model. For a subalgebra, verify that each coordinate spectral cut
    stays in the subalgebra and that its fixed ball is complete. The
    partition lemma itself only needs the bounded fixed algebra and
    its Hilbert completion, which are already checked directly.

59. **Complete the ambient projection metric using only countable
    joins.** *Checked metric argument (§7).* A Hamming-Cauchy sequence
    has a subsequence whose successive symmetric differences have
    summable masses. For each tail, take their countable join. The
    probability of that join is at most the sum of the tail masses,
    by finite subadditivity and continuity of the mass on increasing
    joins. Outside this tail event all subsequence terms agree; their
    Boolean liminf therefore differs from the tail's first term only
    on that event. This gives Hamming completeness without constructing
    the full operator-bounded L² unit ball. In a concrete commutative
    von Neumann algebra, take the join as the orthogonal projection
    onto the closed span of the ranges. Its range is invariant under
    the commutant, so it lies in the original algebra. The checked
    ambient bridge identifies the faithful normal trace mass and the
    action on signs with this Boolean model, including the trace
    distance and all three correction and separation bounds.

60. **Search rational squares instead of solving a real-closed-field
    feasibility problem.** *Checked for every discrete Kazhdan group with a finite generating
    family and computable word problem (§5).* Use part of the strict
    positive slack before extracting a sum-of-squares certificate.
    Approximate the finitely many complex coefficients by rational
    ones, and bound the resulting group-algebra coefficient error
    by the remaining slack. Write a Hermitian coefficient remainder
    as a sum over adjoint pairs. Each pair is absorbed by a multiple
    of the unit plus the square of a two-term group-algebra word,
    using the same algebraic interior identity as the separation
    argument. This yields a rational certificate, with an enumerable
    finite representation. A decidable equality test on words then
    checks an enumerated candidate exactly. This avoids the need for
    a real-closed-field decision procedure in the actual compiler.
    The explicit positive tolerance still bounds the finite error
    from testing word equalities in approximate representations.

61. **Prove full-center ergodicity by scaling two real coordinate
    boxes.** *Checked deduction (the every-gate component).* In an
    internal rank model a central contraction is a coordinatewise scalar
    on each rank atom. Recover bounded real coefficient boxes for its
    self-adjoint real and imaginary parts. Conjugation preserving the
    complex element preserves both parts. Scale their common coefficient
    bound to one and apply the existing real fixed-center estimate to
    each box. Both parts are scalar, hence so is the original element.
    The same decomposition transports the column-fixing conclusion.
    This avoids a separate density or weak-operator closure argument
    from signs to all bounded center elements.

## How to update this log

For each entry, record the manuscript step, the precise replacement
argument, what it preserves or improves, and the weakest still-unproved
ingredient. Mark a proposed mathematical change checked only when its
proof is established; do not infer it from progress on unrelated pieces.
