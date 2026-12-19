# Simultaneous individual degree: statement and proof map

Source: `revision-dec17/main.tex`, Appendix label `comp:simultaneous`
around lines 2435–2550. Declarations below are in
`Papers.LowTotalDegree.Tuple`.

| Manuscript step | Lean correspondence |
| --- | --- |
| Actual sampler with a uniform axis, optional independent extra label, point and raw direction, and two independent uniform type tags | `IndividualVerifierPlayer`, `individualBranchReject`, `individualVerifierReject`. The tag pairs give all nine tested/untested branches. Diagonal questions keep the raw vector while `suffixDirection` discards preceding coordinates only inside the line direction. A zero direction gives the singleton representative and evaluation parameter zero. The optional extra-label type can specialize to the equally sized original label fibers. |
| First retain Alice diagonal/Bob point with first direction and omit the zero vector | `individualDiagonal_labeled_loss`, `individualDiagonalPOVM_legal`, `simultaneous_diagonal_total_degree`. The actual canonical representative is constant over a line at fixed nonzero raw direction. Independent labels average into one legal POVM; the first extraction error is (18K_{6R}m\delta). |
| Charge a bad tuple at one offending coordinate and one component | `axisTupleLabel`, `axisSplitEquiv_hidden`, `hidden_axis_prediction_bound`, `actual_axis_root`, `actual_bad_axis_mass`, `actual_axis_bad_mass_lower`. The polynomial root bound is proved by splitting the degree budget between the leading coefficient and the hidden monomial. The conditional Born masses retain a constant Bob marginal; the test does not expose the hidden point. |
| Bound the same weighted mass above using the tests | `grouped_axis_projected_energy`, `axis_first_energy`, `axis_offending_mixed_upper`, `actual_bad_axis_mass_upper`. Rectangular vectorization leaves Bob's postselection applied last, so no commutation with Bob's point measurement is required. `individual_axis_point_budgets` derives the (9m\delta) and (9\delta) branch charges. |
| Replace bad outcomes with the zero tuple on both sides | `individual_degree_relabel`, `IndividualTuple`, `individual_degree_axis_correction`. They give the three errors with constant ((756K_{6R}+252)m\delta) on the original density, with projective decoded measurements and only legal labels. |
| Exact final typed-strategy statement | `simultaneous_individual_degree`. The proof permits arbitrary finite density matrices; Alice's axis and Bob's point POVMs are projective. The other submitted families may even be arbitrary POVMs because the proof never needs their projectivity. |

Line answers are typed coefficient arrays with exactly the allowed degrees,
and points are typed tuples of field elements. The separate manuscript
remark about parsing malformed binary strings and comparing back to the
original malformed-answer measurements is not asserted here. The appendix's
separate necessity-of-(m) example and comparison with upstream tensor
code proofs are not used in this endpoint.
