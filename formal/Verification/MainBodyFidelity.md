# Main-body fidelity supplements

This supplements [MainBodyScope.md](MainBodyScope.md) for several explicit
claims that appear in the prose of the December 17 manuscript.

- In §1 the two random line/point orientations each accept the original
  shared-bit example with probability one. The line answers are legal
  even at degree zero, while the players' original point tables disagree
  everywhere. See RandomRoles.legal_line_answers,
  RandomRoles.original_points_disagree, and RandomRoles.random_roles.
- A ternary row with three distinct variables needs only two answer bits
  from Alice: the public row parity determines the third. The typed
  four-answer verifier keeps the exact question law. Mapping strategy
  replies in either direction keeps the local spaces and mixed density.
  Compressing already legal replies preserves each joint Born
  probability, and arbitrary invalid replies may be repaired without
  decreasing acceptance. The unrestricted entangled values and the
  existence of attained perfect finite-dimensional strategies agree.
  See TwoBitTernaryGame.compress_outcome_of_legal,
  TwoBitTernaryGame.strategy_space_state and
  TwoBitTernaryGame.same_value_and_attainment.
- In §9, a comparison score below 0.9135 and local scores at most one give
  the exact production bound 0.9139325 with comparison weight 199/200
  and each local weight 1/400. Lean proves the non-strict bound on the
  unrestricted value of the very same represented wire, without altering
  the 0.914 public theorem. See ExactComparisonGap.comparison_lt and
  ExactComparisonGap.fixed_wire_value_le_exact. The distinct choice of
  repetition schedule is documented in [RepetitionSchedule.md](RepetitionSchedule.md).

The classical 5/6 floor for a uniform slot in a three-distinct-variable
row is separately checked by
ThreeVariableClassicalFloor.exists_repairScore_ge_five_sixths. The scope
inventory does not turn abstract
auxiliary lemmas into stronger standalone declarations than the checked
uses needed by the actual halting construction.

The introductory Gaussian-elimination observation is independently checked
in PerfectClassical.lcs_perfect_iff, PerfectClassical.lcs_solver, and
PerfectClassical.lcs_solver_polyTime. A perfect Alice row must be the
restriction of Bob's original table, and Bob's table satisfies each nonempty
displayed equation. Conversely a solution supplies those exact replies. The
solver has native multi-tape polynomial complexity in the framed sparse
binary encoding, by the pinned XORSAT dependency. The analogous XOR
observation in the introduction to the hardness results is proved in
PerfectClassical.xor_perfect_iff and PerfectClassical.xor_solver_polyTime:
one variable per role and question, one parity check per positive-support
entry. Weights, other than the positive-support restriction, do not affect
perfect-classical feasibility. Finite mixtures cannot improve feasibility,
and the best deterministic value is attained despite unused coordinates.


PerfectClassicalXORWire.solve_eq_true_iff additionally connects the perfect
classical criterion to the actual normalized signed wire of the XOR
hardness construction. It retains the native question objects, tests the
original parity sign, and discards exactly zero-mass rows before forming the
binary system. The same common denominator is used in the perfect-loss
statement. Its native polynomial-time certificate includes parsing,
filtering, injective question labeling, role tagging, and Gaussian
elimination, and composes with the existing normalized-wire constructor.
