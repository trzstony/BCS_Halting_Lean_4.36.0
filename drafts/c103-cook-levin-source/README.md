# C103: actual native padded Cook–Levin source

This checkpoint instantiates the verified native answer-reduction
source interface with the actual pinned MIPRE padded Cook–Levin
describer, with exact original encodings and original promise.

- The original MIPRE.TM.CookLevin.Pad.describe and the original general
  MIPRE.TM.Interp.sim_run both compile in the isolated Lean 4.36
  compatibility tree. The old CSLib namespace is relocated to prevent
  declaration clashes with the pinned native CSLib. The only extra port
  changes needed were to qualify Matrix.mul_apply/transpose_apply and
  import Mathlib.Data.List.GetD in three modules. The programs and their
  theorem statements are unchanged.
- Eval/PolyTimeFun preserve exact original serialized input and output.
  Unlike C102, Eval now imports the original Run rather than the smaller
  stand-alone extraction of its checked simulation section.
- The circuit decoder and native binary time proof are uniform in the
  serialized public header, arity/gate cap, and both source questions.
  The Padded arity is exactly 5 * innerDim + 5; the generator preserves
  the original gate order, including the original last output gate.
- The size of the actual packed input, including the unary cap, is
  bounded by a fixed polynomial at the original LOf bit-size, not at
  the numerical halting-time T.
- PaddedSource produces a native valid clause program for the exact
  fixed-width source domain. Its literal W circuit is the standard
  ordered lowering, not a new assumed circuit-construction function.
- The exact source semantics transport the five indexed clause fields
  and least-significant-bit-first serialized addresses, preserving
  disjunction and polarity. The two answer tapes retain their original
  00/01/10 encodings. Hence the same concrete W has the AnswerCircuit
  hypothesis with nativeMIPREPaddedAccept = D.AcceptsWithin.
- The original native source-question sampler and the published
  valid-input promise remain explicit, as in the manuscript.

## Replay

Start from the C101 and C102 compatibility notes. Reuse their checked
modules without changes, except Eval and PolyTimeFun below, which
import the actual Run once it is available. C103 depends on checked
default modules from the C100 answer-reduction and C101 wire snapshots.

Set LEAN_PATH to the pinned .lake package/build library roots followed
by .native_bridge_lib. From formal, with the pinned Lean 4.36 binary:

    python ../drafts/c103-cook-levin-source/build-source-runtime-legacy-c102.py MIPRE.TM.CookLevin.Padded

The final successful upstream replay is
source-runtime-legacy-padded-c102c.log (previous replays prepared
its compatibility dependencies). See the script for the exact
mechanical relocation and import/name adaptations.

Copy the C103 source files to .native_overlay/Papers/LowTotalDegree
and run the listed strict direct checks in manifest order. No C103
abstraction or compatibility file was placed in the default source glob.

## Main combined endpoint

nativeMIPREPaddedProtocol_instantiates constructs the valid native
circuit program and its accepting-pair AnswerCircuit jointly for the
same concrete source, and provides the composed binary verifier PPT
certificate. These are exactly the premises of the existing C100 native
soundness, supported perfect completeness, and Schmidt-rank
declarations. The original question sampler and the published
valid-input hypotheses are explicit; no unrelated recursive compression
conclusion is asserted.

nativePaddedSourceAnswerFintype supplies the finite domain of bounded
answer strings, and nativeMIPREPaddedWidths_pos supplies all five
nonzero address widths. Public packet size includes the unary cap.
