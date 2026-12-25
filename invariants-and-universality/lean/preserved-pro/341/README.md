# Preserved Lean source: §3.4.1 (Gregory's theorem)

The returned package reports compilation and a separate Lean kernel replay of 490 modules (6,700 safe constants, of which 4,189 are theorem constants), with no project axioms. The named results depend only on `propext`, `Classical.choice`, and `Quot.sound`. The recorded compiler output contained 112 warning lines, including linter and deprecation warnings; it was not a warning-as-error build. An independent source audit matched the printed statement and both original Γ arguments. We have not independently replayed this package on the preservation runner.

Entry point: [src/GregoryAudit.lean](src/GregoryAudit.lean), including `InvariantsUniversality.GregoryFragment.printed_firstJump_equivalences_actual_literal_scope`. The [printed statement](https://github.com/shalunov/math/blob/f6cbb349edc8933d1fdfaced691c73d3a0e0aa69/invariants-and-universality/Source/homogeneous.tex#L19-L31) is the original §3.4.1. The archive also checks the original countability hull and ordered-read results.

Build this snapshot in isolation, with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The supplied `stock.txt` and `order` list the stock roots and the exact named-module order. Compile the named files under `src/` in that order into a fresh project object directory. Use the pinned stock and those fresh objects only; do not mix this with the book's other project modules. [KernelReplay.lean](KernelReplay.lean) is the returned kernel check source. This is a preservation snapshot, not part of the verified main-branch build.

Returned archive SHA-256: `917f202efc46844ff7ebf4e501535cb88b433504dee9c63056ced85ccf129a69`. Run `sha256sum -c PRESERVED-SHA256SUMS` in this directory to verify the preserved files.
