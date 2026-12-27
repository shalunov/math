# §10.7.7 · Intersections of individual arcs and spokes

The endpoint [IU1077PageReadback](src/IU1077PageReadback.lean) provides `IU1077.Cap.Development.Incidence.Sewing.Pattern.page_piece_readback`. The direct theorem `piece_intersection` in [IU1077PieceIntersection](src/IU1077PieceIntersection.lean) applies to any two distinct serialized pieces of an actual pattern D on a pre-diagram P. A point in the real coordinate plane belongs to both pieces if and only if it is the image of a common named endpoint. The companion `piece_disjoint_iff` characterizes disjointness by absence of common endpoints.

## Names and coordinates

[PageArcs](src/IU1077PageArcs.lean) uses a disjoint sum of D.Occ and D.SignedFace for vertex names. Each upper and lower arc has an increasing pair of original occurrences with the corresponding D.Stroke. This preserves the two different colors even when both endpoint names agree. The lemmas `raw_index` and `bank_index` read them as exactly the literal port-mate and bankMate pairs. Each address contributes one spoke. Every occurrence belongs to exactly one upper arc. The proof uses Raw.opposite_exists and the actual no-crossing and matching lemmas. At a spoke site there is no lower arc endpoint.

[FanSlabs](src/IU1077FanSlabs.lean) uses the three actual rim positions, in their existing order. The exterior requires a positive perimeter. Its positions start at the final face offset, with the forward perimeter indices in reverse order. The center's horizontal coordinate is the middle rim position for a triangular face and the position of forward index zero for the exterior. The exterior choice lies at the rightmost occupied position. The results `rim_serial` and `exterior_serial` relate precisely these occurrence ranks to the original σ-successors. The empty perimeter has neither an exterior center nor an exterior spoke. A singleton gives one vertical spoke.

[PagePieces](src/IU1077PagePieces.lean) places an occurrence i at (i,0) and a face center at (c,−1/2). The upper arc on [i,j] is the graph of (X−i)(j−X). The lower arc is the negative of that graph. The spoke parameter runs from zero at the corresponding center to one at the actual site. The vertex coordinates are injective. Both endpoints of every piece are different, and every vertex has an incident piece.

## Separation

[ArcSeparation](src/IU1077ArcSeparation.lean) proves strict height separation on the entire inner interval of a strictly nested pair. Uniqueness of the matching rules out shared endpoints between distinct arcs of one color. Nonalternation then gives disjoint or strictly nested intervals. Opposite colors can meet only on the baseline.

[BankSlabs](src/IU1077BankSlabs.lean) proves that horizontal overlap with the occupied fan slab forces the same triangular block. The bank endpoints extend at least one unit beyond each end of the rim slab. Thus the lower graph there has height at most −1. [SpokeSeparation](src/IU1077SpokeSeparation.lean) keeps every spoke in its own slab at heights from −1/2 to zero. Different slabs are disjoint, including the reversed exterior. Equal heights on spokes force the same parameter. For different addresses at one center equality of both coordinates forces parameter zero. An upper arc can meet a spoke at its original site only.

The proof checks individual pieces and their named endpoints. It makes no assertion about suppressing or composing paths, excluding stem-only components, passing to Joint, merging roots, a global embedded diagram, planarity, topology, Euler formulas, disks, CAT geometry, hyperbolicity, the Monster or the printed result as a whole.

## Frozen inputs

The unchanged [immediate provider](localbank-inputs.tsv) is IU1077LocalBankReadback, Git blob `435b09a892187dfc2e46d77fca99a6658ae66705`, source tree `cab7a2a5b8a3b301067e09912b80f231099cdc31`, public commit `95976477aa5796dc1d493b67e33e62946595535c`. The preceding rotation source is pinned at `db0cc7a2d8f2b16c00469f1e5d625326a0c1d31e`. The [input inventory](receipts/inputs.tsv) gives provider order, source and object identities. The [frozen input log](receipts/frozen.log) records 190 matching cached objects, including predecessor audits. Imports select the actual closure. No provider was rebuilt.

The [toolchain](toolchain.txt) uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Stock digests](receipts/stock.sha256) identify the pinned tools, stock sources and objects. The [original nominal inspection](src/PieceHeads.lean) is recorded in [heads.log](receipts/heads.log). The [source inventory](sources.tsv) has Git tree `0ee18f9d003f54d48d17bbf3050ef3d4a41fafb1` using mode 100644.

## Verification

The [build order](order) lists eight mathematical modules and one audit. All nine passed trust-zero Lean with warning failures enabled and implicit declarations disabled. Each passed a separate named invocation of leanchecker. The [checked inventory](receipts/checked.tsv) binds each module to its original source, object digest, compiler transcript and named kernel transcript.

The [audit](src/Audit1077Pieces.lean) prints the definitions, 70 theorem types and 70 individual transitive axiom reports. Its [original transcript](receipts/Audit1077Pieces.compile) checks all 135 declarations across the eight mathematical modules for closed types and available values, safety and absence of added axioms. The permitted transitive axioms are propext, Classical.choice and Quot.sound. The [kernel receipt](receipts/Audit1077Pieces.kernel) is independent.

The source delta consists of SHA256SUMS and its indexed files. To verify exact bytes and records without invoking Lean use `sha256sum --check SHA256SUMS` and `python3 verify-receipts.py`. For fresh compilation use `bash verify.sh` in a separate clean copy with the pinned binaries on PATH and the checked providers and Mathlib on LEAN_PATH. This builds only the listed new modules and writes new records in that copy.
