# Exact rank coordinates of the selected relative commutant

The cut is the actual sum of marked central atoms in the original
rank decomposition. In the original block coordinates this is the
diagonal support projection whose mask is the selected Boolean bit
on the block label. No choice of a new block or alternate set of signs
is used.

- `CornerCoordinateTransport.transport_up` transports the literal
  supported corner using the actual ambient change of basis and the
  coordinates already selected for that cut.
- `CenterMaskedRankModel.up_rank_iff` identifies the finite algebra
  whose inverse coordinate lift belongs to the ambient rank algebra.
  The smaller rank decomposition keeps exactly the original rank and
  multiplicity on every marked class.
- `atom_matches` identifies each transported marked atom with the
  corresponding selected-corner atom. When the original ranks and
  multiplicities are nonzero, `liveEquiv` identifies the marked labels
  with exactly the nonzero selected atoms.
- `CenterMaskedSignSubgroup.subgroup_eq` shows that including the
  unmarked zero atoms changes no represented unitary sign.
- `CenterMaskedInternalRankModel.internal_of_up` converts a description
  of the compressed relative commutant phrased with inverse coordinates
  into the internal rank model. `preserves_old_signs` transports the
  resulting preservation statement to the exact signs used by the
  selected-center ergodicity and contradiction.
