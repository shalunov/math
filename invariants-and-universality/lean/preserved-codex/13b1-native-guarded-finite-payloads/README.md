# Native finite certificates and guarded payloads for §13.B.1

Checked partial of the printed [§13.B.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3403-L3405). Main checked heads: `native_guarded_arcs`, `native_guarded_arc_readout`, `native_clock_no_stops`, and `Progress.complete`.

The finite-certificate lemmas turn unbounded retained writes into a complete readable sequence. The separate model-coded modules construct finite payload carriers, fuse coherent prefix graphs and bitsets, and check projected guarded arcs and a clock that cannot stop because its actual rank debt decreases.

This does not produce a long generic over the original hulls, reflect arbitrary decoded candidates, build either winning strategy, or prove the numbered theorem.

## Verification

The exact production sources are in `src/`; their original strict and independent named-kernel logs and available axiom checks are in `receipts/`. The strict optimized Lean compiler and separate named checker both exited zero for each of these files. An empty original log records no output. Checked axioms are the stock Lean axioms only. The pinned compiler is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are local checks, not a hosted or cold-build verification claim.

`ORDERED-PROVIDERS.tsv` lists all 13 already-published project imports in dependency order with immutable checkout paths, source hashes and original object hashes; it does not duplicate their source. The stock imports are `Mathlib.Data.Nat.Basic`. Stage the public provider sources as the listed nominal modules and compile in that order, then compile the modules from `SOURCE-ORDER.txt` with the verified objects on `LEAN_PATH`. Use `lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o MODULE.olean src/MODULE.lean` and `leanchecker --verbose MODULE`. `SHA256SUMS` covers these published nonbinary files.
