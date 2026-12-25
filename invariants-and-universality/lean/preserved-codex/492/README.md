# §4.9.2: Prime extensions

[`InvariantsUniversality.PrimeExtension.printed_prime_extensions_4_9_2`](src/IU492PrimeExtensions.lean#L61) formalizes [the original theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/prime.tex#L66-L145) (label `jp:extension`, blob `5dfc86097efd55634efb8a016a8b35d8abd39056`).

For an arbitrary standard Borel equivalence relation and positive countable rank, the proof selects one proper Borel ideal and its one disagreement relation. The original relation is strictly below it in Borel reducibility. Every prescribed nonmeager or positive-Haar Borel set contains a continuous injective copy preserving exactly which columns change. For each of the two printed kinds of target, the required homomorphisms are constant modulo the target on a conull set and on a comeager set separately. For a countable family there is one column-preserving copy inside each prescribed large set on which they are all constant.

The [helper](src/IU492Simultaneous.lean) performs the countable typical-set intersection and single-copy choice. The terminal imports the actual [`IU743OriginalDiffuseMarginals`](../743/src/IU743OriginalDiffuseMarginals.lean), not a signature stub. Follow [the explicit named source order](source-order.tsv), using pinned stock imports and only the selected module paths. The two new files use their original module names and exact checked bytes. No existing modules or shared build lists changed.

[Compiler, kernel and axiom verification](verification.md) · [Source and stdout hashes](SHA256SUMS)
