# BCS Halting: December 17 manuscript verification

- `revision-dec17/main.tex`: audited manuscript.
- `formal/Verification/MainTexCorrespondence.md`: exact statements and proof mapping.
- `formal/OPTIMIZATION_LOG.md`: mathematical proof improvements and open ideas.
- `verification-logs/`: clean-build evidence and focused audits.
- Continuous shared-seed measurable selection was excluded.

Run the reproducibility instructions in `drafts/c107-replay/README.md` with
Lean 4.36.0 and the pinned dependencies. The root sources were rebuilt with
no prior project artifacts. The dependency cache is not part of this archive.

Build completed successfully (15164 jobs).

Aggregate: 2018 selected modules; 2018 with owned declarations; 42424 project declarations; 11234 private names.
Aggregate kinds: 27961 theorems; 13784 definitions; 6 opaques; 0 project axioms; 673 other kernel declarations.
Aggregate transitive axiom union: ['Classical.choice', 'Quot.sound', 'propext']
