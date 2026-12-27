# §10.7.7 · Oriented surviving chains and unused occurrences

The endpoint [IU1077RouteReadback](src/IU1077RouteReadback.lean) contains `route_step_read`, `route_sequence` and `surviving_chains`. The namespace is `IU1077.Cap.Development.Incidence.Sewing.Pattern`. The parameter D always denotes the original pattern on a pre-diagram P.

## Actual histories

[RouteWords](src/IU1077RouteWords.lean) chooses one representative of each actual side pair by increasing occurrence rank. The matched sites are unequal. Every address belongs to exactly one such pair. The word is the unique original `pair_certificate` witness. Theorem `route_word_unique` identifies any original Follows history with the prescribed alternating colors and endpoints with this word. The occurrence list starts with the initial site and contains every target in order.

[RoutePropagation](src/IU1077RoutePropagation.lean) proves by induction over the original Chain constructors that every visited occurrence has its raw neighbor on the path, and internal occurrences have their bank neighbors there. This uses the symmetric, functional stroke of each color. Both endpoints are free. Membership is therefore invariant along every stroke in either direction. From a shared occurrence, induction over the other Follows word propagates membership to its initial site. The original interior-stem condition forces that free site to be an endpoint. Increasing orientation excludes the reverse choice. This gives `common_occurrence` without any component hypothesis.

[RouteRemainder](src/IU1077RouteRemainder.lean) defines `unusedOcc` as the complement of the union of those visited occurrence sets. Every site is covered, so the unused occurrences are stems. Both unique colored neighbors remain unused, and the two colored steps remain distinct even if their targets coincide. The empty-address case has no surviving chains and leaves all occurrences unused. There is no assertion excluding components made entirely of stems.

## Traversal and intersections

[RoutePass](src/IU1077RoutePass.lean) sorts each literal stroke into an increasing PageArc of its original color. A Boolean records traversal in pageEnds order. Reversing the stroke keeps the piece and changes the traversal bit. [RouteOrder](src/IU1077RouteOrder.lean) reads the literal letter at every index of Follows. For N visited occurrences the ordered piece indices are zero through N. Index zero is the initial forward spoke. Each letter at k contributes its directed arc at index k+1. Index N is the final reversed spoke. Vertex positions run from zero through N+1, with the occurrences in positions 1 through N. All uses of the total indexing function in the endpoint, coverage and intersection statements are within these bounds.

[RouteVertices](src/IU1077RouteVertices.lean) proves the exact incidence and coverage of the original occurrence vertices and signed-face centers. The real point set `routeImage` is the finite union of the actual OnPiece sets. [RouteJoints](src/IU1077RouteJoints.lean) uses the original Nodup proof to classify all repeated vertex positions. Only the two end centers can coincide. Individual piece names are injective along each history.

[RouteIntersections](src/IU1077RouteIntersections.lean) proves `within_route` at ordered indices i < j. A common point is exactly the occurrence at index i when j = i+1, or the shared center when i = 0, j = N and the two signed face labels coincide. Theorem `first_last_meet` isolates the latter case. Theorem `between_routes` identifies the intersection of two different surviving histories with exactly their common signed-face centers. These statements use the previously proved real-plane piece intersection theorem.

The scope is finite incidence and the original point sets. A same-face chain may close at its center. No continuous embedding, topological gluing, root identification, Joint planarity, Euler formula, disk, CAT geometry, hyperbolicity, Monster or whole printed result is claimed.

## Provenance

The unchanged [immediate provider](pieces-inputs.tsv) is IU1077PageReadback, Git blob `fb257de04db65eafb28e8843e8ff00b757bfcc96`, source tree `0ee18f9d003f54d48d17bbf3050ef3d4a41fafb1`, public commit `809ae523c79e2f52e4cf4d14641efdcc7549ce44`. The [input inventory](receipts/inputs.tsv) records all 199 frozen provider objects including preceding audits, with [cached digests and nominal sources](receipts/frozen.log). The [explicit import index](receipts/imports.tsv) binds each direct import of the new files to its source and object digests. Imports select the actual closure. No predecessor was rebuilt.

[Lean 4.35.0 and Mathlib](toolchain.txt) use Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The initial [inspection](src/RouteHeads.lean) and [log](receipts/heads.log) give the original type interfaces. The [source inventory](sources.tsv) has Git tree `8e1ba715d8dfd0c0ef47f562d3b888ab9082c12a` with mode 100644.

## Checks

The [order](order) lists nine mathematical modules and a separate audit. Each passed trust-zero Lean with warnings fatal and implicit declarations disabled, followed by independent named leanchecker replay. The [checked table](receipts/checked.tsv) binds all ten modules to the source and object hashes and the corresponding raw compiler and kernel transcripts. The [audit](src/Audit1077Routes.lean) records 65 theorem types and individual transitive axiom checks. Its [original transcript](receipts/Audit1077Routes.compile) checks all 140 declarations of the nine mathematical modules for closed types and available values, safety, absence of added axioms and transitive dependence only on propext, Classical.choice and Quot.sound. The [kernel receipt](receipts/Audit1077Routes.kernel) is separate.

The retained delta is SHA256SUMS plus the files it indexes. Use `sha256sum --check SHA256SUMS` and `python3 verify-receipts.py` to validate bytes and records without invoking Lean. For a new build in a separate clean copy with the pinned binaries on PATH and frozen provider objects and Mathlib on LEAN_PATH, use `bash verify.sh`. That script builds only the ordered new modules and writes fresh transcripts in the copy.
