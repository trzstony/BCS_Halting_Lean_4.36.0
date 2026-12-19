# Removing the selected test-representative hypothesis

The relative commutant and its action are the actual compressed H
generator centralizer and the actual gate-germ action.

1. A tracial quotient class has a bounded matrix-sequence representative.
   Uniform boundedness gives one nonzero scalar that puts both Gram
   inequalities inside the coordinate unit ball.
2. `CornerCoefficientTestLift.of_contraction` inflates each such rank
   matrix to exactly the selected ambient cut. Its coordinate image is
   the original rank matrix, including on its off-diagonal entries.
3. `PrecisionHCoordinateLift` preserves the quotient class after the
   scalar multiplication. The scalar is central, so if the unscaled
   class commutes with the compressed H generators, the scaled class
   does too. Applying the checked quotient normalization adapter removes
   the earlier supported-representative hypothesis.
4. `PrecisionHExactNormalization.local_estimate_of_given_polars` uses
   exactly the supplied H polar family, so the H generator action can
   be identified with the same local model used to prove the commutant
   description. Once that identification is supplied, the entire
   represented rank-model sign subgroup is preserved.
