# §11.12.2 · Probability lower bound for rational open covers

The endpoint is IU11122.probability_le_open_cover_cost in src/IU11122OpenCoverLower.lean, line 85. For the same BinaryPushforward and RationalOpenPrices in V, measurability of A in c and inclusion A ⊆ U imply ν(A) ⊆ G(A) as lower cuts. This establishes only the lower bound. No reverse inequality, outer measure construction, regularity, external identification, agreement, thinning, preservation or numbered result is claimed.

## Proof

* IU11122CoverUnions lines 15 and 33 separate the union of the decoded cover by graph witnesses in S, use Sigma to prove measurability, and construct measurable pairwise unions using an internal sequence. Hits supplies inclusion of A in the cover union.
* Line 52 constructs a step graph on the product of the internal omega and c by V.relate and select. The indexed_step recursion starts with the empty event. Prefixes.read identifies its value at n as exactly the union over indices in n.
* IU11122OpenCoverLower line 15 adds only the difference between the next event and the running union. Finite additivity, measure_mono and add_mono bound this increase by the corresponding Totals increment. The unchanged measure_mono in IU11122EssentialJoin derives monotonicity by measurable difference, finite additivity and the additive identity of the empty cut.
* Lines 33, 36 and 41 guard the comparison by three atPair witnesses. V.induct proves it on the entire internal omega. The natural numbers in dPrefixChargeBound are syntactic variable slots.
* Line 72 proves open_cover_reaches for Probability, OpenCover and Totals. Monotonicity transports the rational witness to the measurable union. Increasing continuity applied to the running unions supplies an internal prefix, whose total contains that witness.
* Line 85 chooses the larger rational in the rounded probability cut before considering any cover. Only the prefix witness can depend on the cover. The price identity for A then gives the requested inclusion.

## Provenance and checks

The preceding cover-cost checkpoint has manifest SHA-256 6e7bf35f3a602618f343c418f3cff2a1c0facce2caf75dbd45322b9fa4f79a51. The eight cover-cost providers are pinned at shalunov/math d1bcd2cfe349c638cb6708fbb4958cd7e76aa408 and the four rational interval providers at b61923a9ea2439d79a1954e0e388b37694007628. IU11121DisjointParts at f2149fde8fb17c52854a8a7169f143dd91a0eb07 supplies Prefixes.read, Prefixes.increasing and Prefixes.union. The proof uses the probability on S directly.

receipt/inputs.tsv records the 286 frozen source and object identities and upstream paths. receipt/order.txt lists the 283 reachable predecessors followed by the two new modules. receipt/new.tsv records direct imports and both source and object identities. The strict receipts use Lean 4.35.0 with trust zero, warnings fatal, both implicit options disabled and kernel checking enabled. Each new module has a separate named leanchecker replay. The head, endpoint and axiom audits are bound to the final object and their own stdin. receipt/exports.tsv covers eight theorems and one definition. The only axioms reported are propext, Classical.choice and Quot.sound.

The portable package retains the original manifest with both compiled object hashes. Compiled objects, frozen input bytes and stock caches remain outside the package. INDEX/members.tsv indexes the portable originals including receipt/manifest.tsv.
