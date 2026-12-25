# Preserved Lean source: §9.4.16

The returned package reports a clean pinned build and a theorem-specific replay of 36,887 declarations in an empty kernel environment. The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`. An independent source audit matched the printed statement, including every whole Turing-class fiber and the proved Manthe and Steifer dependencies. We have not independently replayed this package on the preservation runner. The optional checker that replays *all* imported declarations timed out; that is separate from the successful theorem-specific replay.

Entry point: [src/Printed.lean](src/Printed.lean), `InvariantsUniversality.SmoothFiber9416.printed_countable_base_smooth_fiber_counterexample_original_raw`. The [printed statement](https://github.com/shalunov/math/blob/f6cbb349edc8933d1fdfaced691c73d3a0e0aa69/invariants-and-universality/Source/smooth-fiber-fixed-bases.tex#L136-L170) is the original §9.4.16.

Build this snapshot in isolation, with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The supplied `mathlib-roots.txt` and `build-order.txt` identify the stock imports and the project order. Compile the named files under `src/` in that order into a fresh project object directory. Use the pinned stock and those fresh objects only; do not mix this with the book's other project modules. The Lean proof check sources are under `checks/`. See [licenses](licenses/) for the bundled upstream sources. This is a preservation snapshot, not part of the verified main-branch build.

Returned archive SHA-256: `6da13cc80718738de51131f758179830add3b99ddec333727a8abc6c0f353f2d`. Run `sha256sum -c PRESERVED-SHA256SUMS` in this directory to verify the preserved files.
