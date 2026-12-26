# §8.10.1 · Category obstruction to finite detection

Import `DetObstruction`. The Lean theorems in [DetObstruction.lean](src/DetObstruction.lean) are in namespace `IU8101`.

* `category_obstruction` constructs one Borel quotient event with meagre pullback in the ambient product. It is comeagre in the nonempty Polish product of chosen open sets, where each negligible finite quotient cylinder still has meagre pullback. No countable family of these cylinders covers this event pointwise.
* `finite_exceptions` concludes that if every negligible quotient event admits such a cover, then the nonergodic factors form a finite set.

These are the category obstruction and the necessary implication only. The positive and measure arguments lie outside this packet. See [the scope crosswalk](SCOPE.md) for the exact hypotheses, links to the proof steps and the role of classical choice.

## Source and checks

The source is shalunov/math at `c3fe73de6e75d6969a735536f65404cdfa5ae9a3`. [The public-source manifest](final/book-sources.tsv) records Git blobs, paths, file digests and printed excerpts. [The package revisions](final/pins.tsv) include Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. [The toolchain receipt](final/toolchain.log) records executable identities.

All six new modules passed ordinary Lean with `--trust=0 -DwarningAsError=true` and individual stock `leanchecker -v` replay. The 19 explicit axiom reports and [the audit](final/axioms.tsv) of all 79 new declarations use only propext, Classical.choice and Quot.sound. [Axioms.lean](audit/Axioms.lean) rejects unsafe declarations and new axioms. The audit command and hashes are in [its receipt](final/axiom-audit.log). No proof placeholders or native compilation were used.

[Dependencies](final/dependencies.tsv) lists the imported modules, their source paths, SHA-256 values and direct imports in topological order. [Imports.lean](audit/Imports.lean) reads the import headers from the elaborated endpoint. [Checks](final/checks.tsv) records the six local source files and the 81 public book modules required to load the category test. Those 81 objects were absent. Only the needed public inputs were staged with their declared module filenames and elaborated unchanged at trust zero. Their load logs are separate from the [new compiler logs](final/logs/). [Kernels](final/kernels.tsv) associates the new replay logs with object hashes. No objects are shipped. No earlier private proof is imported, rebuilt or replayed.

## Verify the evidence

From the extracted directory, the first command checks the internal digests, receipts and import order. The second also checks every source against the external pinned folders. It takes absolute paths and requires no compilation.

```sh
python3 audit/verify.py
python3 audit/verify.py --book /path/to/shalunov-math --packages /path/to/project/.lake/packages --lean-root /path/to/lean-4.35.0-linux
```

For separate reproduction use the stock toolchain and the copied Lake manifest. Use the module order in `final/checks.tsv`. For public rows the source path is relative to the pinned book, and the filename used for elaboration must be the module name with the suffix `.lean`. Use existing matching objects when available. Put the object directory on LEAN_PATH together with the pinned package objects. The commands in the receipts run from the corresponding source directory.
