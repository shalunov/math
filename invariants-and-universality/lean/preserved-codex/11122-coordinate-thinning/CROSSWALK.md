# §11.12.2 · Universal nullity and one countable set of symbols

The proof covers the coordinate thinning step of geo:l:random, Geometry-of-Measure-Extensions.tex line 1382 at manuscript revision 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

## Checked conclusion

IU11122.coordinate_thinning in src/IU11122CoordinateThinning.lean line 37 takes one IU16410.ZFCModel, the signed-cut carrier S, its rational-ray Borel algebra c, a universally null subset Z of S, and an arbitrary probability μ on (X,b). The supplied graph F is a map on this model's entire omega into a set K. Every row F(n) is itself a measurable graph from (X,b) to (S,c).

The theorem produces a graph E of exact point-atom sets and a graph D of measurable null patches. For each internal index the predicate SymbolPatch verifies the true pushforward law, the atom membership equivalence and the pullback of a target null set enclosing Z outside the atoms. The union B of E is countable in V. The union H of D belongs to b and has μ-mass the empty cut. The set C is exactly Z ∩ B. It is internally countable and belongs to c even when Z itself need not be measurable. For every x in X outside H and every internal n, F(n)(x) belongs to Z if and only if it belongs to C.

## Internal constructions

1. IU11122ReciprocalCovers lines 13–54. UniversallyNullOn asks for a c-measurable enclosure of Z for every atomless probability h on S and every nonempty cut ε, with h-mass strictly below ε by native LT (inclusion and inequality). The definable row reads h through atPair and uses Low for the actual threshold 1/m at every nonzero m. The model's relate and select choose one omega-graph into c. No roster of covers is assumed.
2. IU11122OffAtomHull lines 12–75. The intersection is obtained via an internal graph of complements, union and complement. Nonzero intersection mass would contain a reciprocal 1/m, contradicting the chosen upper bound at m. For the exact pushforward the zero residual case uses the whole complement of the atoms. The positive case intersects that complement with the null hull for the normalized law and uses its exact null equivalence.
3. IU11122SymbolPatch lines 13–71. The real push_probability of μ along f gives η. Pullback yields the patch. FiberAtoms reads nonzero mass of the singleton preimage in μ. The equivalence fiber_atoms_iff identifies precisely the positive singleton masses of η.
4. IU11122PatchFormula and IU11122PatchRoster. PatchPair is a guarded membership formula. The selected pair belongs to the internal product of the power set of S and b. The atom predicate, actual graph entries, target event and pullback are part of this formula. Countability of the chosen atom set follows by extensionality from the pushforward's countable set. Internal projection graphs give E and D.
5. IU11122NullPatchUnion. The successor removes the previous prefix from the enlarged union and applies split_null and measure monotonicity. The induction over V.omega reads graph entries of the prefix and μ. Increasing continuity on the same prefix graph gives zero for the whole union.
6. IU11122CoordinateThinning. The bound cover_bound uses an internal relation whose sections are exactly E(n). Intersection with Z supplies the single countable measurable set C. Only coordinate thinning for the given source probability is asserted. Ground agreement, equivalence to a Lebesgue measure, positive outer mass, forcing preservation and the full numbered result remain outside the statement.

## Inputs and receipts

The eight immediate predecessors match public commit b1d1d5ca2b1299b14a833c3990d6a50625b83e45 in invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/. The retained immediate import IU11122NormalizedRestriction has blob 0a41e6f58c1c0a2f9c0bf17ff3ea65a9fae60fd1. Predecessor manifest SHA-256 9568cf09ae4e8ccb397f354c1654ae224d8090231a236726a85d892a2eb7309c. IU11122FactorMeasure has blob d908e6682eeba09fa7e43aa17f8cdfabdebab5d5 at 052a8760a2de3c14d9523ef2d5706efcf780f786. Selection16410 has blob b8d27baca7f118db132d000b28ce8841404b80cb at f2149fde8fb17c52854a8a7169f143dd91a0eb07.

receipt/inputs.tsv lists all 308 frozen provider paths, revisions, direct imports and identities. receipt/order.txt contains 299 reachable predecessors followed by the seven new modules. receipt/new.tsv binds all seven source and object identities. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned. Strict trust-zero builds have fatal warnings, explicit binders and kernel checking. Each new module has an independent named leanchecker replay. The three audit inputs and outputs are bound to the final object. All 31 exports including 19 theorems and all five SymbolPatch projections were audited. Only propext, Classical.choice and Quot.sound occur.

The portable delivery retains the original receipt/manifest.tsv, raw verification scripts and receipts, and INDEX/members.tsv indexing the included originals. Compiled objects, predecessor source files and stock caches stay out of the archive with their original identities preserved.
