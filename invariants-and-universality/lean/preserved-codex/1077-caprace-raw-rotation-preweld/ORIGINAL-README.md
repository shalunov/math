# §10.7.7 · Rotation before the root weld and the exact effect of that weld

The endpoint [IU1077PreWeldReadback](src/IU1077PreWeldReadback.lean) gives three results in `IU1077.Cap.Development.Incidence.Sewing.Pattern` on the original pattern D.

## Forward descent

Theorem `pre_weld_rotation` descends the original rho permutation to the raw-only quotient of the existing local corner tags.

* [RawOnly](src/IU1077RawOnly.lean) has one generator. A raw stroke from i to j connects the before tag of i to the after tag of j. The swapped stroke gives the other crossed endpoint. The original `pair_certificate` provides the actual alternating word and `Follows.toChain` recovers its incidence history. Induction starts with one raw step. Each append moves through the two literal `normal_bank` equalities and the two crossed endpoints of the next raw seam. This preserves the odd crossing at both endpoints.
* [RawOnlySigma](src/IU1077RawOnlySigma.lean) proves the successor equation before quotienting the tags. For a rim it uses the checked local triangle edge. For a reversed exterior it uses `normal_border` and `prev_rev`. The wrap, singleton and empty cases are explicit.
* [RawOnlyOrbit](src/IU1077RawOnlyOrbit.lean) combines the crossing with that exact successor equation and propagates it along positive powers and power zero. It descends through the original SameCycle quotient to `preOrbit`. Its value at the partner or sigma reads the original after tag. These three mathematical modules precede all new weld definitions.

## Weld comparison

Theorem `joint_raw_decomposition` uses the following results.

* [WeldReach](src/IU1077WeldReach.lean) tests whether a tag can reach an original block start by raw seams alone. The starts are the singleton root, each face's initial local class, and the initial exterior index when the perimeter is positive. The empty exterior has no such index. Induction over the equivalence closure of NormalJoin gives raw reachability or reachability of starts on both sides. In the converse direction, the checked generators connect those starts via the root. This is `raw_weld_split`.
* [WeldJoint](src/IU1077WeldJoint.lean) applies the original `joint_normal_form` to the tags and cuts. The root tag is isolated before the weld. The tags in WeldReach are precisely those evaluated at the original joint at zero. The surjection `afterWeld` sends `preOrbit q` to `orbitCorner q` for every actual rho orbit q.
* [WeldRepresentatives](src/IU1077WeldRepresentatives.lean) evaluates the existing JointRep type before the weld. Theorem `representative_weld_readback` applies to any permitted RepTag witnesses. If either tag lies outside WeldReach, equality in Joint is exactly raw-only reachability. With no ports there are no side orbits and the only pre-weld class is that of the root.

There is no reverse criterion for rho cycles, assertion of orbit injectivity, stem uniqueness or exclusion of other coincidences of representatives. The scope excludes topology, genus, Euler, planarity, embedding, disk, CAT, hyperbolicity, Kazhdan existence, the Monster branch and a proof of the full numbered result.

## Provenance and verification

The [immediate provider](normal-inputs.tsv) is [IU1077NormalReadback](https://github.com/shalunov/math/commit/dcfa27954929e6133665b091ec40cdb03ecb01d3), Git blob `f7b78b8ba0f2fb956ea08bc6962a28e4310f1377`. The [frozen identity record](receipts/frozen.log) covers the [207 cached objects](receipts/inputs.tsv). The [explicit import index](receipts/imports.tsv) binds each direct import to source and object hashes. No predecessor was rebuilt.

The [toolchain](toolchain.txt) pins Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The [initial inspection](src/PreWeldHeads.lean) has a [trust-zero log](receipts/heads.log). The [source inventory](sources.tsv) has Git tree `807981c42a7064bc049ad930c3cd1babc21535e8` for src with mode 100644.

The [order](order) lists seven mathematical modules and an [audit](src/Audit1077PreWeld.lean). Each passed Lean at trust level zero with warnings fatal and implicit declarations disabled, and a separate named leanchecker replay. The [checked table](receipts/checked.tsv) binds source and object identities to the compiler and kernel transcripts. The [expanded report](receipts/Audit1077PreWeld.compile) includes all 47 named theorem types and axiom reports. It checks all 68 declarations of the mathematical modules for closed types and available values, safety, absence of new axioms and transitive dependencies confined to propext, Classical.choice and Quot.sound.

The delta consists of SHA256SUMS and its indexed members. Use `sha256sum --check SHA256SUMS` and `python3 verify-receipts.py` for byte and receipt checks without Lean. For a new build in a separate clean copy with the pinned binaries on PATH and provider objects and Mathlib on LEAN_PATH, use `bash verify.sh`. That command builds only the ordered modules and writes fresh transcripts in the copy.
