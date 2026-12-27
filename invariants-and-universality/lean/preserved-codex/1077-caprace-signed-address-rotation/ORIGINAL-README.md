# §10.7.7 · Signed address rotation and supported corners

[IU1077RotationReadback](src/IU1077RotationReadback.lean) contains the endpoint `IU1077.Cap.Development.Incidence.Sewing.Pattern.rotation_readback`. It applies to every original pattern D on a pre-diagram P. All the permutations use the existing side addresses. A triangle is indexed by its occurrence, so two tiles with equal developed labels retain separate cycles.

## The two permutations and their product

[Rotation](src/IU1077Rotation.lean) defines σ and its inverse. On the rim, σ applies the original `following` and its inverse applies that function twice. On the exterior, the stored index k refers to the forward perimeter but the side arrow points backwards. Thus σ uses the cyclic predecessor of k and its inverse uses the cyclic successor. The permutation τ is the original fixed-point-free `D.pair` in both directions. The product ρ first applies τ, then σ.

[Cycles](src/IU1077RotationCycles.lean) proves the exact powers through a numbered lap, the full orbit and the least positive period at every starting entry. On the exterior, the entry at lap position i has forward index `i.rev`. The results cover the wrap and a singleton. [SignedFaces](src/IU1077SignedFaces.lean) gives an explicit equivalence from σ-orbits to the indexed faces plus one exterior label exactly when the perimeter length is positive. With zero perimeter every σ-orbit has a unique triangular label. The lap lemmas in the endpoint module identify the actual side lists and their developed darts. The exterior reads the reverse of r with every dart flipped.

[Walk](src/IU1077RotationWalk.lean) derives cyclic continuity from the original rim walk and closed perimeter walk, including the last-to-first cut. Applying the original `inverse_address` gives equality in `D.Joint` of the corner after a and the corner before σ(a). The original `joint_pair` then gives invariance under ρ.

[Orbit](src/IU1077RotationOrbit.lean) uses the literal quotient by `Equiv.Perm.SameCycle` for ρ. Two addresses give the same class exactly when some natural power smaller than the order of ρ carries one to the other. The corner before an address descends to that quotient. Applying `D.cornerEquiv` gives `D.orbitVertex` with codomain the supported subtype of `D.vertices`. It reads the original tail. The class of either σ(a) or τ(a) reads the tip. Its image is exactly the tails of side addresses. For an empty contour the orbit domain is empty while the supported vertices consist of the root.

There is no assertion that this latter map is injective or surjective. The scope excludes collapsed topology, planarity, genus, Euler formulas, disk claims, CAT geometry, hyperbolicity, the group existence steps, and the whole printed result.

## Frozen inputs

The immediate import IU1077TieReadback has Git blob `22be85fa289766d7bc5c7be4c143abffa99b9cfc` in source tree `e5eb404f040ee6a8883ff0f95e952367827e3f03`. The [Tie identities](tie-inputs.tsv) bind its original manifests, including SHA256SUMS `e4260d0ecf2f6727e4d22eb7ae699048c7b79609c39c20204b789760572787c0`. The [cached input inventory](receipts/inputs.tsv) preserves the provider order, source and compiled object identities. It includes the original IU1077SideAddresses Git blob `93dbf34234ee065e333c96477943efaf7db7a4c4` and IU1077BankPairing Git blob `9fe9cf5a340ca594ee3e822429682496a649a7a9`. All 175 cached objects including prior audits matched. The imports select the needed closure. The [input log](receipts/frozen.log) records the cached paths before building in a new directory. Earlier provider pins are `a78c92b631aa1f9c1217613cae637a3d86ab2129` for the historical providers, `37ddd0df37676cfea7529da6c0d6d791e6c90bad` for geometry and `8d61cdbc8a3de4867c00d51b5da6a78f52fb8141` for the seed development. No previous module was rebuilt.

[Lean 4.35.0 and Mathlib](toolchain.txt) are pinned at Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Stock digests](receipts/stock.sha256) include the additional Mathlib.GroupTheory.Perm.Cycle.Basic source and cached object. The initial [inspection](src/RotationHeads.lean) and its [log](receipts/heads.log) record the original types and the orbit interface.

## Verification

The [source inventory](sources.tsv) has Git tree `b1402b7709f5be7f0ca97f309c46d3fd34e3c86c` using mode 100644. The [order](order) includes six mathematical modules and a separate audit. Every listed module passed strict Lean with trust zero, implicit declarations disabled and warnings fatal. An independent named `leanchecker --verbose` invocation then replayed each new module. The [checked inventory](receipts/checked.tsv) binds original source, output object, compiler transcript and kernel receipt for every module.

The [audit](src/Audit1077Rotation.lean) prints the 18 definitions, the 59 theorem types and their individual axiom reports. The [original compiler transcript](receipts/Audit1077Rotation.compile) includes the expanded checks on 121 declarations in the six mathematical modules, covering closed types and available values, safety and absence of added axioms. Only propext, Classical.choice and Quot.sound are permitted transitively. The [audit kernel receipt](receipts/Audit1077Rotation.kernel) is separate.

The retained source delta consists of SHA256SUMS and exactly its indexed files. Run `sha256sum -c SHA256SUMS` and `python3 verify-receipts.py` to validate its bytes and records without invoking Lean. For a new build, use a separate clean copy with the pinned tools on PATH and the frozen providers and Mathlib on LEAN_PATH. Running `bash verify.sh` there checks only the ordered new modules and writes fresh transcripts in that copy.
