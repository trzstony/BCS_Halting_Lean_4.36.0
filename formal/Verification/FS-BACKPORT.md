# Friedl–Sudan row/column interpolation backport

The `FSBackport*.lean` files contain source adapted from cslib-frontier,
commit [7c25159ebb6c524deab1ccb0128ec99b9b4c1baf](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf).
The original authors and Apache 2.0 notices are retained in the files.
See LICENSE-cslib-frontier.txt.

The main backport extracts the exact row/column interpolation, locator, and
quotient lemmas. It drops unused upstream proofs and uses a rank-nullity
argument in the pinned Lean 4.36.0 library for the nonzero locator vector.
The original project's Lake manifest was not changed; these are checked
source modules rather than a new external theorem assumption or dependency.
The backport does not claim the entire upstream library builds on Lean 4.36.0.

The decoding proof uses Friedl and Sudan, *Some Improvements to Total
Degree Tests*, [arXiv:1307.3975](https://arxiv.org/abs/1307.3975),
for bilinear sampling and the iterative correction argument. The low-error
halving/descent also follows the quantitative form used by
Harsha, Kumar, Saptharishi and Sudan, *An Improved Line-Point Low-Degree
Test*, [arXiv:2311.12752](https://arxiv.org/abs/2311.12752).
