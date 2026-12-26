# Section 6.1.1: simultaneous well-orders from an ordinal decoder

[Printed statement and relevant proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L69-L87). This is a checked component, not the full numbered theorem.

[`literal_simultaneous_of_ordinal_decoder`](src/IU611NativeOrdinalBind.lean#L49-L65) proves the original same-model `IU611.Simultaneous` conclusion for every supplied internal `S ⊆ HC`, given an internal first-order definable, functional ordinal decoder and a decoded ordinal for every element of each rooted `T(a)`. It constructs the internal assignment via least ordinal definitions; neither a well-order nor an assignment is supplied as a premise. This does not construct that decoder or ordinal coverage from `AD+`, and does not prove the Hjorth separating-family step or the other printed equivalences.

## Native verification

Stock Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The import closure uses stock Lean and the 14 exact public project sources pinned at `605648919bcbb450787b42a0b6dbea69db6ad4f1`, listed in [PUBLIC-ORDER.tsv](PUBLIC-ORDER.tsv). No Mathlib import was needed.

The [exact stdin audit input](receipts/checked-input.lean.txt) incorporates the unchanged public ground module and the two exact new source bodies in separate sections, with the same theorem names and stock/public import closure. [The native command](receipts/invocation.txt) used trust zero and warnings as errors, exited 0, and [its raw output](receipts/strict-and-kernel-term-audit.log) reports fourteen named explicit kernel proof-term rechecks via `Lean.Kernel.Environment.addDecl` and fourteen transitive axiom probes (standard trio or no axioms). These are not separate `leanchecker` runs and no new compiled objects were persisted. [Source bindings](receipts/source-bindings.txt) record original verification hashes.
