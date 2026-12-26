# Theorem 8.10.1 · Finite detection

Import `Printed8101`. The complete ordinary classical statement is [FD.printed_finite_detection_8_10_1](src/Printed8101.lean). It proves both equivalences and both head representation assertions on the same product of coordinate quotients. The four new files under `src/` have 253 lines in total.

For every sequence of nonempty Polish Borel spaces and countable Borel equivalence relations, the category assertion uses the Baire property of the pullback. The measure assertion quantifies over all sequences of Borel probabilities and uses the completed product. For either reading every negligible quotient event has a pointwise countable cover by negligible Borel joint prefix cylinders if and only if some tail consists of ergodic factors. For every head containing the exceptions and every measurable quotient event, the symmetric difference with a Borel event on that head has such a cover.

[Scope and dependencies](SCOPE.md) records how the concrete quotients match and which proof inputs are used. In particular the measure contradiction uses the independent public singular probability from the §8.10.2 source. This is an alternative witness for the last implication of the printed proof. The classical result does not formalize the separate real-code choice argument under ZF + AD.

## Revisions

* [Printed lines 1515–1633](printed/8.10.1.tex) come from [InvariantChoice.tex](printed/InvariantChoice.tex) at shalunov/math `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, blob `2cc034353cd9a50c6549fd7924becdadce71f143`.
* [Recent-coverage.md](printed/Recent-coverage.md) and the public proof inputs are pinned to `1c0e64a049f92c85189bf3eb685820ef40514e41`. At this revision line 433 identifies the §8.10.2 source. There is no §8.10.1 row. [Public provenance](final/public.tsv) gives repository paths, Git blobs, SHA-256 and local paths.
* [Pins](final/pins.tsv) and [toolchain](final/toolchain.log) identify Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the Lake dependencies.

## Evidence

The [ordered closure](final/dependencies.tsv) lists every module in the imported environment with direct import row numbers and SHA-256. Every book and local source is supplied. Stock Lean and Lake packages are pinned externally. [Checks](final/checks.tsv) records compiler logs, object digests, original digests where available and kernel receipts. The 81 book modules and six category modules retained from the checked obstruction were reused without re-elaboration or replay. All 81 book sources match the refreshed public revision. Only the 20 absent public imports required object generation. All 20 matched the published object digests exactly, including Printed8102. Seven inherited linter warnings in the public imports are preserved. These inputs were unchanged.

Each new proof module passed `lean --trust=0 -DautoImplicit=false -DwarningAsError=true` and independent `leanchecker -v` on that module. See [individual logs](final/logs/). [The trust-zero audit](final/axioms.raw) contains the actual endpoint, key definitions, direct constant dependencies, and axiom scans for all 32 declarations from the four new modules. Eight use no axioms. The remaining 24 use only propext, Classical.choice and Quot.sound. [The audit program](audit/Axioms.lean) rejects new axioms and unsafe declarations. The separate [audit receipt](final/axioms.log) binds it to its output. No objects or native code are shipped.

## Verification

Run the first command inside the extracted packet to check the bundled sources, topological order, original manifests and receipts. The second additionally checks all external Lean and Lake paths and the public Git tree, including both revisions. It takes absolute paths. Neither command runs Lean or uses the network.

```sh
python3 audit/verify.py
python3 audit/verify.py --lean-root /path/to/lean-4.35.0-linux --packages /path/to/project/.lake/packages --book-git /path/to/shalunov-math
```

For independent reproduction use the listed module names and source files in [checks.tsv](final/checks.tsv) order. Prepend the output directory to LEAN_PATH in the pinned Lake environment. Existing matching inputs can be used directly. The source filenames in the proof directories match their module names. The command, source digest and status are in each compiler receipt. Inspect [the import reader](audit/Imports.lean) and [its log](final/headers.log) for the compiled dependency inventory.
