# Five-prediction answer reduction: statement and proof map

Source: `revision-dec17/main.tex`, Appendix “Simultaneous low-degree
testing and answer reduction,” subsection “Answer reduction with one uniform
line test,” label `comp:answer` (corollary around lines 2602–2614).

All declarations below are in `Papers.LowTotalDegree.Tuple`.

| Manuscript statement / step | Lean declaration |
| --- | --- |
| Five Boolean arrays and exact acceptance by extendability | `AnswerCircuit`. The first two encodings are injective; `extend` is the completeness direction and `read` is the soundness direction of projecting satisfying arrays to accepting pairs. `FiveLayout.satisfies` specifies the five literals of every accepting circuit input; `CircuitCheck` represents the two input wires and one output wire per gate. |
| `h = Σ m_i + 5 + s`, `d=4h`, actual characteristic-two field | `wireCount`, `canonicalFiveLayout`, `GateWire`, `verifierField`, `verifierField_card`, `verifierField_bounds`, `fieldPower_linear`. The chosen (q) is the least power of two meeting the manuscript's bounds with (c_0=3200); (q<25600(h+1)) since (s≤h). `verifierField_classical` supplies the proved unconditional (R=100). |
| (F_u) and the polynomial certificate | `CircuitCheck.gatePoly`, `CircuitCheck.eval_acceptPoly`, `CircuitCheck.acceptPoly_degree`, `FiveLayout.acceptance_certificate`, `FiveLayout.decoded_acceptance`. |
| Exact question distribution, answer width, and checks | `FiveDraw`, `fiveAliceQuestion`, `FiveAnswer`, `fiveAccept`, `fiveVerifierReject`. The sampler uses uniform seed, independent uniform (z,v), and three independent bits (`Fin 8`). Alice's full direction is retained in the line query, (v=0) omits its comparison, and Bob's identity is checked in all eight branches. Line answers are vectors of exactly ((h+5)(d+1)) field coefficients; Bob supplies (h+5) field elements. Wrong-format Alice constructors are rejected. |
| Perfect consistent, commuting completeness | `five_verifier_perfect_completeness`, specialized by `answer_reduction_completeness`: on the same pure state, both measurements are projective and their supported pairs commute, remain state-consistent, and have zero rejection for every draw. |
| Actual branch budgets and total-degree extraction | `fiveVerifier_actual_budgets`, `actual_verifier_extraction`: (r≤δ), (sum_i a_i≤8δ); actual labeled line questions give (e=16 K_{6R}δ) for extracted projective tuples on the working state. |
| Root soundness for both types of bad polynomial tuple | `actual_five_prediction_chain`, `actual_outside_mass`, `actual_identity_mass`. Every prediction uses exactly the visible block of the actual (i)th question. The five are charged simultaneously by (30e+3A), divided by (1-d/q), and the false identity is charged by (2(r+e)). No extra per-component comparison premise remains. |
| True-seed decoder and private replacement | `FiveLayout.readArray`, `decodeEncoded`, `actual_reseed_component`, `finish_private_reseed`, `five_verifier_projective_soundness). The re-seeded decoder only sees its own original question. |
| Arbitrary finite POVMs, unchanged state, stated (C) | `common_local_dilation`, `attachDensity_prob`, `five_verifier_soundness`, `answer_reduction_soundness`. Common local dilations retain every submitted outcome probability; their final decoded measurements compress to the original spaces, with the original density matrix. `answerReductionConstant` is (950+5200K_{600}), using (R=100). |
| Exact Schmidt-rank inequality, even when no strategy attains the threshold | `minSchmidtRank`, `pureStateDensity_prob`, `answer_reduction_rank`: (E(H,1-δ) ≥ E(W,1-Cδ)). Finite pure states are described in canonical local bases, and the strategy comparison preserves the original vector itself. |

The construction and proofs use a uniform finite seed, which includes the
manuscript's binary seed by instantiation with `Fin ℓ → Bool`. A question
or answer is represented by its array/tuple of field elements, not by the
parser for a particular binary serialization. Both directions are
conditional on the stated circuit hypothesis; the proof does not assume a
succinct-circuit compiler. The field, wire counts, and arithmetization are
formalized. `TupleVerifierArithmetic` bounds the factored identity check by
(65s+4h+12) field operations and gives a (2(d+1))-operation Horner
evaluation per line component. `TupleVerifierWireSize` checks the logarithmic
bit width of a field element and the quadratic wire-field-operation bounds.
The checkable Boolean evaluator `fiveWireVerifier` is free of polynomial
construction and is exactly equivalent to the typed verifier
(`fiveWireVerifier_exact`). `TupleSearchedBinaryVerifier.searchedBinaryWireVerifier_exact` connects the
typed check to an executable implementation on binary coefficient vectors.
The modulus search is proved to succeed, its field is algebraically identified
with the canonical field, and addition, convolution/remainder multiplication,
and finite inverse search use explicit vectors, with their field laws checked.
The named executable-verifier endpoints
`searched_answer_reduction_completeness`, `searched_answer_reduction_soundness`,
and `searched_answer_reduction_rank` transfer the same exact guarantees to the
Boolean check on binary coefficient wires. `TupleBinarySearchCost` checks the
counted trial-division/remainder operations and a polynomial coefficient-operation
bound for the actual modulus search. A full binary machine-time theorem that
also composes the source routines and the conditional-linearity scheduler
composition remain separate from these checked statements.
