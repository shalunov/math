# §10.7.7 · Literal generators for equality in the joint quotient

The endpoint [IU1077NormalReadback](src/IU1077NormalReadback.lean) gives `normal_generators`, `normal_occurrence_readback` and `joint_normal_form` in `IU1077.Cap.Development.Incidence.Sewing.Pattern`. Everything is on the original pattern D and its actual occurrence, side and quotient types.

## Corner tags and generators

[NormalOrigins](src/IU1077NormalOrigins.lean) proves that raw occurrences correspond bijectively to positions in the individual face blocks and the turned exterior. Injectivity uses the actual local intervals and their disjointness from each other and from exterior positions. Surjectivity uses the cumulative offsets. A forward exterior index k occurs at rendered index k.rev.

[NormalCorners](src/IU1077NormalCorners.lean) takes the disjoint sum of the face-indexed local vertex quotients, the rendered exterior positions and a singleton root. Before and after use the indexed local class and its cyclic successor, or the exterior position and its cyclic successor. Both crossed bank endpoints agree already as tags. The only generators of NormalJoin identify a raw before tag with the after tag of its actual mate, or the root with a face start or the first position of a nonempty exterior.

## Both descents

[NormalForward](src/IU1077NormalForward.lean) evaluates the tags with the checked localToJoint, exterior orbit corner and original joint at zero. Both endpoint equations are checked at each occurrence. The raw equations follow from joint_raw, and the starting corners read the original root.

[NormalStarts](src/IU1077NormalStarts.lean) reads a global cut by its before tag and the terminal cut by the root tag. [NormalSuccessor](src/IU1077NormalSuccessor.lean) proves agreement with the local after tag inside each block. At a wrap it computes the exact next offset or final cut and proves both tags are block starts. This step uses the initial corners alone. The last face can be followed by a nonempty exterior or by the terminal cut.

[NormalInverse](src/IU1077NormalInverse.lean) reads literal Raw.Position values. It verifies both endpoint orientations of a seam, then descends through Raw.Join. The base and stem equations descend through Splice, with both bank directions following from equal tags. [NormalEquiv](src/IU1077NormalEquiv.lean) proves both inverse equations, constructs the equivalence between NormalQuot and Joint, and deduces that evaluation of two tags agrees exactly when the tags are related by Relation.EqvGen NormalJoin. In an empty contour there is only the root tag.

[NormalReps](src/IU1077NormalReps.lean) gives a tag witness for every original JointRep. An orbit can be represented by any actual address belonging to it. The root tag and a strict interior stem's front tag give the other cases. Theorem repTag_eq_iff applies to any two such witnesses. Theorem jointRep_eq_iff states the equivalent existential criterion.

The result allows overlaps. It makes no assertion of orbit injectivity, a restriction of collisions to the root, stem uniqueness, topology, planarity, Euler characteristics, disks, CAT geometry, hyperbolicity, the Monster construction or the complete printed result.

## Provenance and verification

The [immediate provider](jointcover-inputs.tsv) is [IU1077JointCoverReadback](https://github.com/shalunov/math/blob/96f40bf0474f9db341a576d6939d36a461b0c2d8/invariants-and-universality/lean/preserved-codex/1077-caprace-local-bank-joint-cover/src/IU1077JointCoverReadback.lean), Git blob `1054e72cb7f0bc2c26b74a383529a3b9b6333302`. The [frozen identity record](receipts/frozen.log) covers the [197 cached objects](receipts/inputs.tsv), including the checked joint cover and its dependencies. The [explicit import index](receipts/imports.tsv) binds each direct import to the actual source and object digests. No predecessors were rebuilt. The dual curves are outside the dependency path.

The [toolchain](toolchain.txt) pins Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. An [initial interface inspection](src/NormalHeads.lean) has its own [trust-zero log](receipts/heads.log). The [source inventory](sources.tsv) has Git tree `229dc5e0294d426e4d3c33eed20706300c29f627` for src with mode 100644.

The [order](order) lists nine mathematical modules and a separate [audit](src/Audit1077Normal.lean). Each passed Lean at trust level zero with warnings fatal and implicit declarations disabled, and a separate named leanchecker replay. The [checked table](receipts/checked.tsv) binds the original source and object identities to the compiler and kernel transcripts. The [expanded report](receipts/Audit1077Normal.compile) includes all 71 named theorem types and axiom reports. It checks all 130 declarations of the mathematical modules for closed types and available values, safety, absence of new axioms and transitive dependencies confined to propext, Classical.choice and Quot.sound.

The retained delta consists of SHA256SUMS and its indexed members. Use `sha256sum --check SHA256SUMS` and `python3 verify-receipts.py` to validate the bytes and records without invoking Lean. For a new build in a separate copy with the pinned binaries on PATH and frozen provider objects and Mathlib on LEAN_PATH, use `bash verify.sh`. That command builds only the ordered modules and writes fresh transcripts in the copy.
