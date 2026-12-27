# §11.12.2 · A single strict point-mass tier

IU11122.point_atom_tier_bound in src/IU11122PointAtomTier.lean, line 14, takes the signed-cut carrier S of V, its rational-ray algebra c, any internal probability η on that space and a positive internal natural m. It constructs the internal set T of points z in S whose singleton mass contains the rational 1/m and proves V.AtMost T m.val. Membership is strict because the mass is a lower cut. The conclusion gives a graph in V injecting T into m.

At manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9 the label geo:l:random is at line 1372 in Geometry-of-Measure-Extensions.tex, Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. The relevant sentence on the laws of the coordinate maps is at line 1382. The line range 1266–1267 is elsewhere in this revision.

## Proof

1. IU11122AtomTierRoster line 13 separates T in S using an extensional singleton test, the singleton event's membership in c and a pair of the actual η graph. The signed_singleton theorem supplies measurability. Line 35 turns an injective internal list into an internal graph on omega by V.relate and select. Off its domain the events are empty. Inside the domain they are disjoint measurable singletons by injectivity.
2. IU11122AtomTierWeights line 13 builds one graph assigning the Weight k m cut to each k in the model's omega using dLow, all_cuts and internal selection. Line 28 uses Prefixes.apart, finite additivity, weight_add and add_mono. Downward closure puts the Weight 1 m cut below each arriving singleton mass.
3. IU11122AtomTierPrefixes lines 13–23 guard the comparison with graph witnesses. V.induct proves that every internal prefix contained in the roster domain carries at least the corresponding weight. Line 58 applies measurable_prefixes and this comparison at the successor of m. The cut of weight (m+1)/m contains 1. Monotonicity puts that rational in the full mass, contradicting UnitOne.
4. IU11122PointAtomTier line 14 rules out an injection from the successor of m into T. The internal cardinal lemmas num_card, below_cardinal, mem_succ and sub_bound yield an injection from T into m.

This establishes only a single point-mass tier. No countable union of tiers, general measure-algebra atom assertion, residual probability, universal nullity or preservation result is claimed.

## Provenance and verification

The original warm checkpoint manifest at original-workspace/intervalprice has SHA-256 4542a0e0fc034e2299be6094d6484c5de6aeea29d57e88e85d691be0cbc8e023. Its five new sources match immutable shalunov/math revision 179189269f11872ee2a4d78753185b1c4b4c8157. Their hashes remain in the inventory with reachability zero. The new proof imports IU11122CoverUnions from db0cc7a2d8f2b16c00469f1e5d625326a0c1d31e, Git 6fbca311359e80e422361bedc26c88d933bd6fcc. It uses an arbitrary η and no interval-price or binary-law premise.

receipt/inputs.tsv records all 293 frozen providers and receipt/order.txt the 284 reachable providers followed by the four new modules. receipt/new.tsv contains the source and object identities with direct imports. The Lean 4.35.0 strict receipts use trust zero, fatal warnings, both implicit options disabled and kernel checking enabled. The Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. Each new module has its own independent named leanchecker replay. The head, endpoint and axiom audits are bound to their input and the final object. The eight theorems use only propext, Classical.choice and Quot.sound. The guard definition is axiom-free.

The portable archive retains receipt/manifest.tsv and a separate INDEX/members.tsv for the portable originals. Compiled files, predecessor sources and stock caches are omitted with their recorded identities preserved.
