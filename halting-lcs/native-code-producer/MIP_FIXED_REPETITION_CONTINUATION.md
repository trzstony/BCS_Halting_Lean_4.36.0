# Executable fixed repetition of a one-round verifier

The fixed number of rounds here is the number of **parallel copies in one round**, not sequential interaction. The actual verifier remains an executable private-coin two-player one-round verifier. It packs each tuple into a fixed-radix numeral, samples independent coordinates by decoding one uniformly distributed numeral, and accepts iff every coordinate accepts; players see only their own encoded question tuples.

- `NativeMIPRepeatedCodec`: actual polynomial routines, digit widths, `repeatVerifier`, seed/product equivalence. Strict `priority2.log`.
- `NativeMIPBaseMatch`: typed interface for seed-consistent rectangular games, including rejection of padded answers.
- `NativeMIPRepeatedMatch`: `Match.repeated` transports this interface to actual independent repeated game. Strict `priority8.log`; axiom outputs shown there for repeat weight and accept.
- `NativeMIPBaseMatchValue`: `Match.value_eq` for executable sampled verifier versus matched game. Uses exact role tagging, private-seed point-mass branches, merged question law and acceptance consistency, zero-weight question padding, reject-only answer padding and mixed-POVM/pure-projective value conversion. Strict `priority7.log`, standard three axioms only.

The fixed 1/2 soundness threshold further uses the separately checked DSV repeated-game bound and concrete short-answer matching.

- `NativeMIPRepeatedValue`: `Match.value_repeat` joins executable fixed repetition, product match, and value bridge. Strict `priority7.log`, standard three axioms only.
