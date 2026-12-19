# The uniform line and one-oracle-query corollary

Use BCSHalting.sharp_line_absolute to read the December line theorem with
C = 3200 and K = 256(1 + 101·2^122). This endpoint returns question-independent
projective measurements on the two original spaces and tests all three
comparisons on the input density. The third comparison is the event that
there exists a point of the line where the two restrictions differ. The
older RevisedTensor.theorem11_absolute uses a different, larger constant.

OracleCorollary.one_query_sharp_absolute specializes the one-query bound
to this same K. The lower bound on the equally weighted rejection
probability is exactly α/[2(1+8K)]. There is no change of density, and the
same point measurement B_x appears in both branches. The classical
branch has finite verifier coins, an exactly uniform query marginal,
causal prefix effects for Alice's response instrument, and final
acceptance or rejection that depends on the reply only after that
transcript. OracleCorollary.one_query_sharp_with_R retains the classical
decoding assumption and replaces K by K_R.

The implementation groups each transcript effect according to whether it
rejects for the fixed candidate reply, then represents the Born terms
as squared Hilbert–Schmidt amplitudes. The grouped rejection effects are
between zero and identity. Replacing B_x by the evaluated Bob decoder
changes the amplitude norm by at most √(8Ku), where u is the line
rejection probability. This is proved directly on the original density,
using square roots of effects; a temporary projective dilation is not
needed. Exact replay conditioned on Bob's decoded table provides an
ordinary classical conditional response rule that sees only the public
history and the next verifier message, even when several verifier coin
draws have that same view. This gives the lower bound α for the replaced
experiment. OracleCorollary.one_query_perfect certifies preservation of
honest polynomial-table perfect completeness.

Reproduce with the pinned environment:

    lake build Papers.LowTotalDegree.OracleCorollarySharp
    lake env lean Verification/OracleCorollarySharpAxioms.lean

The four audited declarations use only propext, Classical.choice and
Quot.sound.
