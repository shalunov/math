# §10.7.7 · From local bank corners to the original joint quotient

The endpoint [IU1077JointCoverReadback](src/IU1077JointCoverReadback.lean) gives three theorems in `IU1077.Cap.Development.Incidence.Sewing.Pattern`. The pattern D, face type, local vertices, bank matching, side addresses, rotation orbits and joint quotient are the existing ones.

## Forward map

[BlockJoint](src/IU1077BlockJoint.lean) defines `localToJoint u` on the literal quotient by `LocalJoin u`. A corner j goes to the joint at the sum of the face offset and j.val. The proof uses `local_join_iff` to recover the two actual matched occurrences. Their two endpoint equalities are `joint_stem`. At the local cyclic wrap, the terminal cut is the next block offset. Both that offset and the initial offset map to the original root by `joint_offset`.

[JointRanks](src/IU1077JointRanks.lean) reads the inverse of the local equivalence before applying the forward map. For stem width w, a rear port numbered t on the original bank has rendered index 2w+2−t and represents local rank t+1. Its next cut has rank t. Rank zero maps to the root and rank w maps to the orbit corner of rim zero. When w is zero these two descriptions overlap. Each rim corner maps via its own actual side site. The endpoint `local_joint_readback` includes the first rear wrap and the tip readback via sigma.

## Turned exterior

[JointExterior](src/IU1077JointExterior.lean) reads the original forward perimeter index k at reversed index k.rev. The original `exterior_sequence` gives both encoded endpoints. At rendered index i the address is exactly `onExterior i`, namely the exterior summand at i.rev. The successor corresponds to sigma on that address. This gives `exterior_joint_readback`, with separate `joint_exterior_wrap`, `joint_exterior_singleton` and `joint_exterior_empty` proofs. No exterior address is introduced at length zero.

## Representative coverage

[JointOrigins](src/IU1077JointOrigins.lean) starts from `joint_represent`. In a nonempty contour the terminal cut wraps to occurrence zero. Induction over cumulative offsets locates an earlier occurrence in an actual face block. Subtracting the final offset locates an exterior occurrence. For empty ports the only joint is the original root and the occurrence, face, exterior index and orbit types are empty.

[JointCover](src/IU1077JointCover.lean) proves surjectivity of `readJoint` from the finite sum of actual side orbits, a root tag and strictly interior stem ranks. The endpoint `joint_representatives` gives an actual address for the orbit case. For each interior rank t it exhibits both the front and the rendered rear occurrence at local position 2w+3−t, using the preceding bank edge indexed by t−1. The cover allows repeated representatives. No converse for orbit equality, reverse kernel, uniqueness, topology, planarity, Euler, disk, CAT, hyperbolicity, Monster or full numbered result is claimed.

## Provenance and checks

The [immediate input](localbank-inputs.tsv) is IU1077LocalBankReadback, Git blob `435b09a892187dfc2e46d77fca99a6658ae66705`, public commit `95976477aa5796dc1d493b67e33e62946595535c`. The [frozen checks](receipts/frozen.log) bind TieQuotient, TieBlocks, RotationOrbit and the other actual providers to the [190 cached objects](receipts/inputs.tsv). The [import inventory](receipts/imports.tsv) binds direct imports to source and object hashes. No predecessor was rebuilt. Dual curves are outside this dependency path.

The [toolchain](toolchain.txt) pins Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The [initial inspection](src/JointCoverHeads.lean) has its own [trust-zero log](receipts/heads.log). The [source inventory](sources.tsv) has Git tree `a5122f6d69ed170a038193ec1f3cf76eec81f725` for src with mode 100644.

The [order](order) lists six mathematical modules and a separate [audit](src/Audit1077JointCover.lean). Each passed strict Lean at trust level zero, with warnings fatal and implicit declarations disabled, and a separate named leanchecker replay. The [checked table](receipts/checked.tsv) records the source, object and individual transcript hashes. The [expanded report](receipts/Audit1077JointCover.compile) includes all 43 named theorem types and axiom reports. It checks all 66 declarations of the mathematical modules for closed types and available values, safety, absence of new axioms and transitive dependencies confined to propext, Classical.choice and Quot.sound.

The retained delta consists of SHA256SUMS and its indexed members. Use `sha256sum --check SHA256SUMS` and `python3 verify-receipts.py` to validate bytes and records without invoking Lean. For a new build in a separate clean copy with pinned binaries on PATH and frozen provider objects and Mathlib on LEAN_PATH, use `bash verify.sh`. That script builds only the new ordered modules and writes fresh transcripts in the copy.
