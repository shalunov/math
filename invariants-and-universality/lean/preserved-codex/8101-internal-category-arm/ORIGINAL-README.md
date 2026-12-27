# §8.10.1 · internal category proof

Import `IU8101CategoryDetection`. The endpoint is `IU8101.FO.Category.category_finite_detection`. The table `final/targets.tsv` maps 35 named results to exact source lines and the corresponding strict, kernel and axiom records. For the endpoint’s literal input and output see the end of `final/Axioms.raw`. The printed crosswalk and scope are in `SCOPE.md`. This packet covers the category reading in the model. Combining it with the separately assigned probability reading remains pending.

## Source order and identities

* `final/pins.tsv` identifies the manuscript, the immutable book checkout, Lean 4.35.0 and the pinned Mathlib revision. `final/toolchain.log` records the actual compiler and checkout. This proof's transitive imports use stock Lean and the book.
* `final/new-sources.tsv` lists the 41 new normal Lean files in load order. `final/headers.tsv` is the direct import dump from the compiled head. `final/dependencies.tsv` numbers all 2,539 transitive modules in topological order. Direct import rows remove duplicate imports. Lean paths are relative to the toolchain's Lean source tree. Book paths are relative to shalunov/math at the book pin. Local paths are relative to this packet.
* `final/checks.tsv` binds source, Git blob, actual object and receipt identities for each of the 165 book and local modules. `final/public.tsv` pins the 124 inherited source files and published receipt paths, manuscript and ancestor indexes. The original ancestor delivery, checks and SHA manifests are identified there. The public archive normalizes build path prefixes in logs. The hashes for inherited logs in this packet refer to those published bytes. The original pre-normalization hashes are in the pinned ancestor's `ARCHIVE-DELIVERY.tsv` and `final/checks.tsv`. The original receipts and the normalized public files were compared, and the inherited source and object identities matched the original checks. No ancestor was recompiled or replayed. The archive contains only new proof sources and evidence, without copies of inherited code or compiled objects.

## Original evidence

Each new source has an individual strict `--trust=0 -DautoImplicit=false -DwarningAsError=true` compile receipt in `final/logs/*.log` and a separate `leanchecker -v` receipt in `final/logs/*.kernel`. The latter also binds the object SHA-256. For each of the four independent audit programs, the corresponding top-level log binds its own source, input objects and output digest.

* `audit/Kernel.lean` and `final/Kernel.raw` record fresh kernel submission of every theorem declaration in the 41 modules under a fresh name. All 288 passed, including generated declarations.
* `audit/Axioms.lean` and `final/Axioms.raw` check all 438 declarations for safety and axiom dependencies and print the direct dependency sets. Only propext, Classical.choice and Quot.sound occur. The file includes the key definitions, signatures and 35 explicit named axiom reports.
* `audit/ChoiceFootprint.lean` and `final/ChoiceFootprint.raw` check all reachable declarations from five roots. The final theorem reaches 1,922 declarations and uses the AD-specialized proof and countable choice for reals. Unrestricted internal DC, its selection lemma and the DC version of the public enumeration are absent from these five dependency closures. The standard Lean metatheory axioms are distinct from choice inside the represented model.
* `audit/Imports.lean` produces the raw import graph. The full graph includes 2,374 stock Lean modules.

To check packet integrity after extraction, run `python3 verify.py` at the archive root. It validates the manifest, source and receipt hashes, graph order and audit coverage offline. It does not invoke Lean, download dependencies or modify the sources.
