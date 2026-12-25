# Recorded verification

Compiler: Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.

- The final 43 new modules compiled with warnings treated as errors. See the [compiler ledger](evidence/current-compiler.tsv).
- The [first kernel pass](evidence/current-kernel-replay.log) replayed 200 declarations in 42 new modules; the [open-cover pass](evidence/cover-kernel-replay.log) replayed two more. Nothing in either new replay list was skipped. The [96 named axiom reports](evidence/current-axioms.tsv) and transitive traces use only `propext`, `Classical.choice`, and `Quot.sound`. The [terminal log](evidence/terminal.log) prints the complete theorem and its dependencies on axioms.
- The original records give successful source checks for all 151 frozen predecessors. Those were not compiled or replayed in the final run. The final archive retains those three earlier archives unchanged.

The delivered final archive had SHA-256 `6f6545cb40b507dadf9214fb3a982951e92b89ca43d14c034705897c1071428f`. Publication independently checked all 914 recorded member digests across the four nested archives, all 194 source hashes and imports, and the 28 existing source blobs. Publication used the recorded compilation and kernel evidence without rerunning Lean.
