# C102 native source-runtime bridge

C102 reuses the five checked default C101 wire modules and the checked
isolated C101 compatibility modules in ../c101-source-runtime. None of
the C102 material is placed in the default source glob. The checked
pinned source is kept separate from the in-progress port of the actual
padded describer.

## Checked endpoints

- SourceTreeList reads an original pair-spine list into exact head tree
  words. The full serialized state has zero additive growth per iteration.
- MIPREGateRead and MIPRECircuitRead read the actual MIPRE output
  serialization, preserving the arity, operation order, constant values
  and indices. Exactness for a well-formed circuit needs a public cap
  covering its arity and gate count. Malformed tree shapes fail, and
  oversized numeric indices are capped before unary materialization.
- PreparedCfg/PreparedRun give a binary polynomial-time certificate for
  a fixed finite-symbol machine from arbitrary serialized prepared work
  tapes and a unary clock. The finite storage represents the native
  positions, work tapes, symbols, control and full accumulated output.
- PreparedTapeLoad and MIPREInit construct the actual published
  dispatcher's starting control, program tape, serialized environment and
  unary budget for an arbitrary original Data word, with empty
  continuation/counter/scratch and the seven marked blank input tapes.
  This has an exact legacy simulation relation and a native PPT proof.
- MIPREFinalEntry proves the actual dispatcher reaches its final check in
  exactly result.size + 7 transitions, head at the first raw data bit.
  MIPREFinalUnique proves that control occurs at most once (after it,
  the published final routines cannot return to it). MIPREReturnRead
  recovers the exact first preorder subtree, excluding trailing garbage.
  MIPREReadPrepared uses a bounded first-time search, retaining the
  unique original final state. Every operation has an actual native PPT
  certificate for a unary clock.
- MIPREImportedSim contains the upstream Apache-2.0 generic resource
  and sim_run section verbatim except namespace relocation and line
  wrapping. It does not import the unrelated game acceptance layer.
  MIPREEval links original Eval and its cost to a concrete binary
  polynomial clock, yielding the exact original serialized return word.
- MIPREPolyTime proves every original PolyTimeFun induces an actual
  deterministic binary PPT transducer between precisely its own
  serialized input and output encodings, using its original polynomial
  cost bound. This is the runtime bridge, not yet a pinned instantiation
  for the specific padded Cook–Levin describer.

## Replay

Use Lean 4.36.0 from bcs-goal/toolchain and the pinned .lake library
roots. The original MIPRE source is bcs-goal/repetition-port.
From formal, run the checked C101 replay setup first. The additional
legacy dependency command for this checkpoint is:

    python ../drafts/c102-source-runtime/build-source-runtime-legacy-c102.py MIPRE.TM.Interp.Step

It relocates legacy Turing declarations in the isolated compatibility
tree. The apostrophe-free log for the legacy compile is
bcs-goal/source-runtime-legacy-step-c102.log; the old source itself has
deprecation/unused-tactic warnings under Lean 4.36. The checked C102
sources use warningAsError=true and the standard project linter set.
Copy C102 source files to .native_overlay/Papers/LowTotalDegree/ and
run check-source-native-c101.sh one module at a time, in the order in
the supplied manifest. This script adds the isolated .native_bridge_lib
to the pinned Lean path. The exported C102 audit is independent of the
unverified padded describer port.

The optional Games names patch in the compatibility script is for the
separate in-progress padded describer dependency closure; it is not used
by the audited runtime bridge.
