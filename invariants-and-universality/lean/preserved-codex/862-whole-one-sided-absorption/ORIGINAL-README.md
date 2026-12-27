# §8.6.2 — One-sided absorption

[Printed theorem and proof, lines 839–885](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L839-L885). The full manuscript has Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. Lines 41–63 set the ambient theory and direction of comparison.

## Result

`IU862.printed_one_sided_absorption_8_6_2` in `src/IU862OneSidedAbsorption.lean` takes an arbitrary `IU823FO.Model` and `IU823FO.AD` on that model. The result constructs a unique Martin ultrafilter L. The degree quotient, subsets, probabilities, witnesses, ordinals used as lengths, and graph-coded arrays all belong to this same model. In the native notation, `Projects` and `Strict` list the source law first.

* Lines 19–29 give both forms of the representation criterion. A degree ultrafilter is strictly below L exactly when it is an image of L and is represented by a Borel probability. For each map on degrees the image is constructed, and strictness of that image is equivalent to representation. The row predicate tests every internal subset of degrees by a probability-one Borel subset of its pullback.
* Lines 30–40 give the graph of the printed pair map for each strict witnessing map, and strictness above L of every tensor with L outermost and a nonprincipal second factor on any carrier.
* Lines 41–56 give the unique fair law, the internal family of shifted laws, existence of tensors and representing rows, and the equivalences for every degree and all choices of those rows. Lines 57–62 prove the binary equivalence for every degree ultrafilter, including existence of its tensor.
* Lines 63–78 handle a list of any internal length n. A constant image extends the list beyond n. Its law is strict because principal laws self-commute and Martin does not. Internal graph construction preserves each prescribed coordinate, including when n is nonstandard. The ordered laws start at the empty array, satisfy the tensor append rule and are strictly below L.
* Lines 79–100 give the independent countable product, the full outcome graph and its pushforward on all events. Every factor agrees with the law witnessed at that coordinate. The same product restricts to each ordered finite marginal and is the only ultrafilter with these marginals. Its strictness implies strictness at each finite stage by composing any putative reverse reduction with restriction.

The proof applies `IU881.Freeze.no_failureCode` at the original model and its AD proof. It feeds this result to the existing client and its strict-predecessor representation lemma. The obstruction, representation, section and commutation conditions are not assumptions of the theorem. The new finite-prefix argument uses the checked §8.6.1 determination theorem and the checked iteration graphs.

## Verified imports

* [Client](https://github.com/shalunov/math/blob/2248e4bce3e6df5bbedc51d24fe503834fb54e9f/invariants-and-universality/lean/preserved-codex/862-strict-predecessor-conditional-client/src/C862Receiver.lean), Git blob `9a16e21f4241bf793c07e66a0109c124bb0b3e99`.
* [§8.8.1 input](https://github.com/shalunov/math/blob/a85fb33337f60614bc3a2d5ea1caaa3f3f80f776/invariants-and-universality/lean/preserved-codex/881-whole-martin-outer/seal/src/IU881MartinOuter.lean#L46), Git blob `6566bacaee213ee406b9afed7975ec3596b63e04`.

`imports.tsv` gives the 1,323 project imports in topological order, with the revision and path relative to shalunov/math, Git blob, SHA-256 of the source and selected object, and direct imports. `provider-receipts.tsv` locates the original public manifests and receipts. `inputs.log` records the pin checks, including the donor's pre-append source-order hash in its original receipts. The client public run log uses an original-workspace marker for the work root.

The two closures share 412 identical sources and direct import lists. For `IU823Scope` the donor provider table records object `30475f6af9c79e6f79aeb5cba2b65be6d229a451719e074d31d6e6aa7ea9f0e4`. This build uses the frozen client object `b90bcc7c181ca1bbe7ada9f6b164abc2e801e62ddf18630d0850d8be0def23b4` throughout. Both refer to source blob `d718f06ac4e74089205811a2cdea504159936b17`. The other 411 objects match directly. The local dependency cache retained 790 client inputs and provisioned 533 missing objects from immutable public sources, each checked against the published object hash. The cache uses ordinary Lean compilation. There is no donor audit or donor kernel replay in this package.

## Checking the two new files

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Linux x86_64. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The 925 platform inputs are pinned by the three Platform.tsv parts in the public §8.8.1 release. Their concatenated SHA-256 is in `inputs.log`.

Use a fresh directory with `src/`, `imports.tsv`, `source-order.txt`, `TerminalAudit.lean` and `verify.py`. Put the pinned Lean tools on PATH and the platform and external project object directories on LEAN_PATH as absolute paths. Keep the two new objects off this input path. Run `python3 verify.py`. The script checks input hashes before and after, compiles the two new modules with trust zero, implicit variables disabled and warnings as errors, and invokes the stock kernel checker by name for each new module. The controller checks the exact co-import types and the complete terminal type. It audits the transitive axioms of all five new declarations.

`run.log` records the invocations, status codes and digests. `checked/manifest.tsv` binds the sources and objects to the raw logs in `checked/logs/`. Successful strict builds are silent. `checked/logs/audit.log` includes the expanded terminal type and original axiom output. `checked/axioms.tsv` gives the parsed results. `SHA256SUMS` covers all delivered members except the checksum list itself.

The initial parser expected bare axiom names. Lean printed universe suffixes on Classical.choice and Quot.sound because the controller enables universe display. Both compilers, both named kernels and the Lean controller had already exited successfully. The corrected parser checked the unchanged source, objects, commands and raw receipts in the original workspace via `python3 verify.py --check-original-logs`. Its separate `parse.log` records the final checks. This mode depends on the original work paths and objects. Use the default mode for a fresh check elsewhere. The actual endpoint type is at lines 333–563 of `checked/logs/audit.log`, followed by the five axiom reports.
