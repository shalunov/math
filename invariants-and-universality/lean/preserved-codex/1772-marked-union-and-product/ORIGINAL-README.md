# §17.7.2 • The generic union of signed marks at one omitted site

The new entrypoints are `MixedBV.Ground.Relative.Native.Signed.Inputs.marked_union` in `IU1772TagMap.lean` and `MixedBV.Ground.Relative.Native.Signed.marked_product` in `IU1772TagProduct.lean`. The second specializes the first to the existing tagged product over S ∪ {i} for i ∈ D outside S. This is a step in the graph construction. The numbered theorem remains open.

## Exact scope

The first theorem uses an actual Inputs d with prefix P and parameters n, t, j, U, F, H from the signed successor. Its additional hypotheses are GroundZF M, D ∈ M, D ∈ n, i ∈ D and Regular M n. A name for the union exists before any generic is chosen. For every Generic d.next G its marked targets partition t. The union has one first coordinate per target, either the outside tag t or a unique source in t. These cases are disjoint. The image graph is the intersection with t × t. Its domain is separated from t by the existence of an image, and both sets belong to the extension. For any prefix names reading the original guest and host tables, this graph is an injection on exactly that domain, preserves edges and nonedges, and sends each source strictly above itself.

The product theorem starts with the unchanged hypotheses of signed_prefix, namely GroundZF M, transitivity, Hyp M D L, ground V with Scale M D L V, ground S ⊆ D and i ∈ D outside S. It keeps the actual preparation and first graph, the same successor and its ground ordinal tables. It quantifies over every internal bounded matrix K and every hereditary preparation name H₀. None of these names is required to satisfy an elementary station condition. The theorem obtains actual guest and host names from signed_prefix. In particular the graph conclusions in this specialization have no supplied readout premise.

For each generic over the tagged product, the successor filter is the existing decoded i-coordinate. The same projected prefix filter gives the front preparation generic and back first-graph generic over M. The host reads precisely the edges present on that back filter. The proof also constructs names for the mark set, guest and host on the full tagged product, with equal valuations there and on the indicated projections. Thus the induced partial map and its domain are sets in the full product extension as well. Every actual image has a successor index in the required block with its target satisfying the trace formula in the preparation extension.

There is no assertion that every source receives an image. Neither the existence of an elementary station sequence, its stationarity, a generic filter, the all-site iteration, the Display or universality is proved. No genericity over an intermediate extension is asserted.

## Proof map

1. Events constructs Inputs.TagEvents by ground separation, proves tagEvent_iff and reifies the union as a hereditary name. Inputs.markedAt z is the exact separated subset of conditions carrying a mark at z.
2. Dense proves insert_outside and mark_same_prefix for arbitrary old support. In the fresh case room enlarges the internal injection bound and the proof checks both orders of each mixed pair. In the occupied case the condition is retained. Inputs.target_dense and has_target then give totality on the target side.
3. Union uses directedness, the literal comparison of entry sets and the two-mark rules to prove common_prefix, no_collision, unique_source and partition.
4. Map uses pair_read to identify both edge values on the same prefix filter and proves Inputs.marked_union.
5. Back projects that prefix filter to the first-graph order and reads its edge union.
6. Lift constructs the two ground table lifts. The second reads the actual coordinate edge with the original branch tag.
7. Product applies the unchanged signed_prefix and offsite_image at the one site and proves marked_product.

The source is [Boundary-of-Universality.tex](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3315-L3386), blob 3405598aa5649ec089a6998847d2ebdaf4b58f4c, lines 3315–3330 and 3378–3386, with the [local application at lines 5294–5304](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5294-L5304).

## Verification and providers

Run `python3 verify.py` from this directory to check the original sources, manifests, hashes and original receipts offline. No compiled objects are packaged. The separate Check.lean file applies the full product theorem at its exact type and prints the general endpoint and principal lemmas. The replay imports only the predecessor into the initial kernel, then adds the seven new modules in order. All 45 declarations were checked, including 34 named theorems. Eight additional definitions were checked by name. No generated helper was omitted. The axiom audit allows only propext, Classical.choice and Quot.sound.

The public predecessor is shalunov/math at bfc144638a0eadf2e2deeb583d5885e1dcbe5ed0. The original 343 inherited providers and 20 signed providers are identified by predecessor.tsv in their exact nominal order. The published stop and signed files are under invariants-and-universality/lean/preserved-codex/1772-internal-stopped-signed. The original closure and nominal manifests, including their published parts, and the receipt bindings were compared with this pin. The local predecessors were left unchanged. No predecessor proof was replayed.

The supplied sources.tsv lists the seven new modules. nominal.tsv gives the complete 370 nominal modules. closure.tsv gives all 3,747 reachable sources with deduplicated direct edges, path, version, Git blob and SHA-256. The two generated Mathlib ZFC files require the staged Basic and Rank at the head of the Mathlib search path, using the original ActualSecondSignedDTwo provider. Keep the nominal actual-ground-forcing provider.

For a new build use a separate working directory with the compiled IU1772SignedPrefix and its dependencies on LEAN_PATH. Lean is 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Mathlib is 56a005855ea17e0b0958f73ec801ae140b0a1679. The command `bash build` compiles only the new modules at trust zero with warnings fatal and runs the separate checks. The optional `python3 closure.py TREE_JSON LEAN_SRC LAKE_PACKAGES [PUBLIC_CHECKOUT]` compares the generated inventory with the public recursive Git tree at the stated revision, the distribution src/lean and the Lake packages. The stopped and signed sources must be alongside their compiled providers. Original receipts are under logs. Object digests may differ across installations.
