# Native tuple answer reduction: arbitrary raw replies

The module adds two endpoints for the literal native protocol:
native_raw_answer_reduction_soundness and native_raw_answer_reduction_rank.

The original emitted questions and private-tape law are unchanged. The
inputs are arbitrary finite reply labels with arbitrary Boolean-word
spellings. A spelling need not be valid or injective. Each party parses its
own outcome, using dummy for malformed Alice packets and zero for malformed
Bob packets. An originally accepted pair is still accepted after these
readouts. Merging POVM effects over parser fibers on the original local
spaces and density therefore cannot increase rejection.

The soundness bound uses the same answerReductionConstant and the same
source-game extraction as the typed endpoint. The rank comparison uses
the same success thresholds, with the raw protocol's rejection functional
on its right-hand side. No raw-reply hypothesis is added.
