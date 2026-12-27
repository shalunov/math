# §11.12.2 · The internal roster of all point atoms

IU11122.countable_point_atoms at src/IU11122CountablePointAtoms.lean line 53 takes the same V, the signed-cut carrier S, Rays V S c and any single Probability V.toSets S c η. It produces a graph F from V.omega to the power set of S, and a set B. The initial row is empty. For every positive m in the internal naturals, F(m) contains precisely those z in S for which the singleton mass cut contains the positive ratio 1/m. Each row admits an internal injection into its index, including row zero.

The theorem identifies B both as the set of all z in S with nonempty singleton mass cut and as the union of the rows indexed by V.omega. It proves V.AtMost B V.omega. This establishes the point-mass countability step for one supplied probability in the discussion at Geometry-of-Measure-Extensions.tex line 1382, label geo:l:random, manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. No residual probability, thinning, agreement, preservation or numbered theorem is claimed.

## Construction

1. IU11122PointTierGraph lines 13–24 define and verify the guarded row formula. The rational code is the ordered pair of the model's one and the current index. Membership requires the extensional singleton, a measurable event and a pair of η. The positive branch is equivalent to testing membership in the actual singleton mass cut by signed_singleton and map_at. At line 52, V.relate and select produce one graph. The positive rows exist by point_mass_set and have the bounds from point_atom_tier_bound by extensionality.
2. IU11122PointTierUnion line 13 proves the positive reciprocal criterion for a nonempty cut. From an internal p/d in the cut one obtains 1/(2d) < p/d by p ≥ 1 and d > 0. Downward closure yields the required positive row. Lines 31 and 46 separate the union inside S by graph witnesses and prove both directions of the singleton characterization.
3. IU11122CountablePointAtoms lines 13 and 32 separate a relation on the internal product of omega and S. Its sections restricted to B equal the original rows. Composing each row bound with inclusion of its index into omega supplies the small-section premise of IU16410.ZFCModel.cover_bound. The resulting injection is an object of V.

## Verification and custody

The original single-tier manifest has SHA-256 9bb46e18d2f22f7e1698c4cd47767d8db64f2b7f50f4ad345304bd7b582656f4. Its four source blobs match shalunov/math 6ee19e07a634d016a806a59912d47d22b32bd4d8 at invariants-and-universality/lean/preserved-codex/11122-single-point-atom-tier/src/. The direct predecessor is IU11122PointAtomTier Git c2f04174e6e6d0867013443f5b2947d56edaf7b9.

receipt/inputs.tsv records 297 frozen source and object identities. receipt/order.txt lists the 288 reachable providers followed by the three new modules. receipt/new.tsv records direct imports and new source and object identities. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned. The strict checks use trust zero, fatal warnings, both implicit options disabled and kernel checking enabled. Each new object has an independent named leanchecker replay. The heads, endpoint and axiom audits bind their own inputs and the final object. All nine theorems use only propext, Classical.choice and Quot.sound. The guard definition is axiom-free.

The portable archive includes the original receipt/manifest.tsv and a separate INDEX/members.tsv for all portable originals. The original receipts keep the hashes of compiled objects, unchanged public providers and stock inputs whose bytes are omitted.
