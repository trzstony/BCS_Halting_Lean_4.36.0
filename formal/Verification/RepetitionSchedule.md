# The concrete repetition count in §9

The manuscript writes k = ceil(28/(C₀gᵇ)) after applying the
Dinur–Steurer–Vidick projection-game bound to the base game with certified
gap g. Its displayed proof obtains repeated value at most exp(−14) and
hence below 10⁻⁶.

The native Lean compiler keeps the exact §8 base layout and rational gap
g, but uses the already formalized repetition bound from the pinned
upstream library. This bound involves the answer-alphabet sizes, so the
native definition is:

    k = ceil(28 / (C * (g / M)^13)),

where C is a fixed positive rational weakening of the upstream constant,
and M is the product of the padded base answer-alphabet sizes. The
arithmetic lemma uses an alphabet-independent exponent 13 and the
explicit weakened rational gap g/M; it proves repeated value at most
exp(−28), hence below 10⁻⁶. This is the same form as the manuscript's
schedule after renaming the gap to g/M and setting b=13, but the native
count generally differs from the count obtained by inserting the
unweakened g in the manuscript's formula.

The repeated game still consists of exactly k independent copies of the
same base game, accepting only if every copy accepts. The compiler's
three-variable questions, conditional samplers, branch weights, perfect
completeness, and same-state recovery all use that very same repeated
game. No efficiency bound or numerical precision cutoff is claimed.

Sources: RepetitionGapArithmetic.count, RepetitionGapArithmetic.repeated_value_lt,
RepetitionIntegration.exists_uniform_count_sound, BaseToRevisedVerifier.copyCount,
and NumericRepetitionCount.countCode_exact. For an adjustable target the
coefficient is additionally weakened to C·min(1,cap); the corresponding
native wire is documented in [AdjustableNativeEndpoint.md](AdjustableNativeEndpoint.md).
