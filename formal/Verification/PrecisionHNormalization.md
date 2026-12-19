# Quotient normalization from h_locH

- `PrecisionHRootConjugation.eventually_token` realizes every actual
  gate-germ root by an available (canonical) token on a large set.
- `PrecisionHRootConjugation.root_conjugate_commutes` takes a supported
  corner contraction family whose exact rank-coordinate class commutes
  with the fixed compressed H generators. It shows that this class also
  commutes with each of their conjugates by an actual gate-germ root.
  The proof passes the rank-normalized bound to the tracial quotient,
  using the same polar unitary and exact local coordinates.
- `PrecisionHNormalization.HasTestRepresentatives` is the remaining
  local representative hypothesis: each element in the compressed
  relative commutant is a central scalar times a class represented by
  such a supported contraction. It is not an assumption of normalization
  or of a finite model of the full gate action.
- `PrecisionHNormalization.action_normalizes` deduces full normalization
  under this hypothesis. A root is an involution by characteristic two,
  so the verified single conjugation direction gives the inverse
  direction as well. A subgroup closure argument then applies to all
  elements of the actual elementary group on gate germs.
- `PrecisionHRankSigns.preserves_rank_signs` transfers this normalization
  to the actual sign subgroup once the selected relative commutant is
  identified with an internal rank model.
