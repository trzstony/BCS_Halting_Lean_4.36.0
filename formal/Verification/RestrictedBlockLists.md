# Restricted lists in the block test

`RestrictedBlockLists.restricted_list_values` gives the exact sandwich
`θ / K_R ≤ 1 − ω* ≤ 1 − ω_cl ≤ θ`, using the manuscript's
`BCSHalting.sharpBlockConstant R` equal to
(256(1+(1+R)2^{122})). Restricted game values quantify only strategies
supported on the given nonempty allowed lists. A list is represented by
its predicate on total functions, invariant under equality on its block.

The original state, in pure-state density form, is passed to
`BCSHalting.sharp_block`. Every excluded codeword forces a whole-block
disagreement on that block. The unconditional Bob marginal is independent
of Alice's block, so the exact expected exclusion rate is a convex
combination of the codewords' exclusion rates. The classical upper
bound plays a minimizing codeword and uses any listed word only when
its restriction is excluded. The supremum argument does not assume
an entangled optimum is attained.
`RestrictedBlockLists.restricted_attained_perfection` exhibits an actual
deterministic winner when the restricted entangled value is one.
