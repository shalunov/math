# One cofinal chain (§4.9.3)

The endpoint is [`InvariantsUniversality.PrimeExtension.printed_one_cofinal_chain_4_9_3`](src/IU493OneCofinalChain.lean#L19). It checks the [printed theorem](https://github.com/shalunov/math/blob/b81b38564149a4bd1950db6a442eeae7b270c73e/invariants-and-universality/Source/prime.tex#L151-L165), label `jp:jump`, on the original recursive stages.

* The stages are proper Borel ideals and their degrees form a strictly increasing cofinal chain over standard Borel domains. Every nonmeager or Haar-positive Borel restriction retains the degree.
* A stage is prime to its predecessors, to relations classifiable by countable structures, and to relations potentially `Π⁰_(α+1)`. The countable-product clause uses one common copy for the independently chosen coordinate targets.
* The actual quotient of Borel degrees supplies the least supporting stage and the monotone strict jump. For every positive countable Wadge level, the graph of that same jumped stage lies strictly above every set at the printed level.

## Source selection

[Source order](source-order.tsv) selects one logical source per module: 199 previously public book sources, 32 previously public LeanPool sources, and five files delivered here. The table records the repository-relative path and Git blob on each row, and SHA-256 where recorded. Use the listed logical module names, not basename discovery. In particular this lane selects the `verified/post-halfway` category source, not the differently imported same-name copy under other packages. The LeanPool sources, licensing, and upstream pins remain in [the existing package](../../preserved-pro/9416/README.md). The optional Wadge-to-Friedman–Stanley transport is not needed or included.

This is a normal source distribution with an explicit dependency order, not a new global build target. [Verification](verification.md) distinguishes the existing producer checks from this source-only publication.
