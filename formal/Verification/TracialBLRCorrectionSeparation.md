# §7 correction and separation: scope

The standalone spatial result is
`ProbabilityBLRManuscript.correction_and_separation`. It applies to each
ergodic probability-preserving action of the manuscript's elementary group on
a probability space, with ordinary invariant-event ergodicity. No finiteness,
atom structure, tracial-quotient representation, or finite invariant
sigma-algebra is assumed. Rank r is n+4 and r ≥ 10¹² suffices.

- For distinct codewords modulo null sets, the original Hamming distance is
  in [1/2−10⁻⁴, 1/2+10⁻⁴].
- The bound for the original sign is C_r(η+ρ), with the actual generator maximum
  η and the actual independent reference-pair defect ρ.
  The proof gives C_r = 100+1204·pOneFactor(n)².
- If η=0 and ρ≤1/100, the same action has an exact codeword within 3ρ.
  Fixedness is derived from η=0.
- The binary orbit uses the original arbitrary prescribed matrices taking e₁
  to each nonzero column, with identity prescribed at e₁ and positive sign at
  zero. This is relevant before rounding: the proof compares the prescribed
  defects directly across the rounding instead of assuming an arbitrary
  input has choice-independent transports.

The analytic route first proves the 10⁻⁴ angle on the actual Koopman action
and identifies fixed subspaces with conditional expectation onto the actual
invariant sigma-algebras. The three-row parity argument only restricts to the
invariant event on which corrected parity is wrong and all margins hold.
There, the predictions' exact parity makes the three original failure events
cover the event; the conditional bound of 0.1 on each failure makes it null.
The finished invariant one-step proof has move at most 2ρ and new defect
at most 3600·10⁻⁸ρ. The geometric limit in the complete Hamming space of
measurable signs gives the sharp factor three and all exact binary pair
equations.

The separately checked endpoint
`TracialBLRCorrectionSeparation.correction_and_separation` gives all three
conclusions in the commutative tracial quotient used in the halting proof,
allowing varying finite dimensions and atom partitions. That model is not
assumed in the standalone spatial result. The separate checked endpoint
`ProbabilityBLRAbstractSeparation.correction_and_separation` gives all
three conclusions for any complete Hamming-metric Boolean probability
algebra. The orbit construction preserves the actual generators, defects,
and prescribed transports. `ProbabilityBLRNormalMass.complete_hamming`
derives the requisite metric completeness from countable joins, a
faithful probability mass, and normality; the actual joins and ambient probability model are constructed in
`ProbabilityBLRAmbientProjections` and `ProbabilityBLRAmbientCorrection`.
`ProbabilityBLRAmbientSigns` proves the sign-to-projection bijection,
equivariance, symmetric difference as sign multiplication, and the exact
trace-distance formula. See `ProbabilityBLRAmbient.md` for the strict
endpoint replay and axiom checks.
