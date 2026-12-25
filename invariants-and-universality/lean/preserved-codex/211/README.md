# §2.1.1: Least finite supports

[The printed theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L60-L179) (label `ls:thm:rowcore`, TeX Git blob `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`) is proved by four statements in [`IU211Rowcore`](src/IU211Rowcore.lean#L118): the bit-change and row-permutation actions, each under fair-product probability and category.

The proofs cover all finite heads, the common least support for the same label across a prescribed countable family of lists, and the disjoint decompositions for the full list and each conditional list. The bit-change case also handles any prescribed countable collection of infinite heads, with finite pieces as in print. The row-permutation case allows every permutation within each infinite part, including one part for the full permutation action.

Import [`IU211Sections`](src/IU211Sections.lean) for the Borel enumeration on a typical domain, literal conditional-list reads, and [simultaneous Borel versions on one typical event](src/IU211Sections.lean#L135). The original Borel ZFC theorem is covered; the later AD extension is not claimed.

Use the isolated [source order](source-order.tsv). In particular the exact [prior row-permutation module](src/IURowPermutation211.lean) is included as a dependency, and the source order selects the [narrowed category implementation](../241/stock/IUBorelCategoryStock.lean) with the original logical module name. Do not co-import a wider same-name category module. The [TauKU dependency](../../marked/TauKU.lean) carries its existing [attribution](../../marked/PORTING-TauCeti.md). The two public dependencies and the aggregate build remain unchanged.

[Recorded verification](verification.md) · [Exact source and receipt hashes](SHA256SUMS)
