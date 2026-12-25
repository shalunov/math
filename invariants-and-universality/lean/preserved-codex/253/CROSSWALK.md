# Constant or injective · Lemma 2.5.3

The two endpoints in [ConstantOrInjective.lean](src/ConstantOrInjective.lean) are
`LS.ls_injective_one` and `LS.ls_injective_omega`. They specialize a single proof
to the subtype `↥({0} : Set ℕ)` and to `ℕ`. Each takes a Borel function into a
Polish space equipped with its Borel σ-algebra. The shared theorem
`LS.constant_or_injective` works for second-countable Hausdorff targets.

For each function the same existential witness `g` is continuous and injective,
preserves and reflects `P`, and satisfies one of the following on its range.
Either all values of `f` there equal a single value, or `f` is both continuous
and injective there. Neither endpoint assumes a plan, an embedding, a
continuity set, a coloring hypothesis or a result about target relations.

## Source and scope

[Least-Supports.tex, lines 1078–1238](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/Least-Supports.tex#L1078-L1238)
has Git blob `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`. The section uses Polish
targets (lines 897 and 1039–1040). The lemma itself has label `ls:injective` at
1086 and ends at 1189. Lines 1191 onward begin the application to an
idealistic relation and the paired-column lemma. Those later arguments are
outside this result.

[Public JPCube](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/lean/marked/JPCube.lean)
is reused unchanged at [JPCube.lean](../../marked/JPCube.lean), Git blob
`568cd3e3073cb8e87c760dc58690488dddd34773`. See [its license](JPCube-LICENSE).
The other Lean modules in this bundle were written for this proof.

## From the manuscript to Lean

| Lines | Lean declarations in namespace LS | Checked step |
| --- | --- | --- |
| 1078–1084 | [Base](src/Base.lean) · `X`, `P`, `H`, `H_closed`, `mem_H`, `block`, `mem_block` and [P_iff](src/ConstantOrInjective.lean) | A cell is an entire function from ℕ to ZMod 2. For each column separately the set of rows at which those functions differ is finite. The translation subgroup consists of all arrays zero off D. It is closed and compact. |
| 1091–1094 | [Cube](src/Cube.lean) · `cantor_continuity_set`, `infinite_cell_fibres`, `fill_cells`, `cube_reduction` | A bijection enumerates pairs (cell, bit). Its first projection labels the fibres for `JPCube.LocalFree`. The nonmeagre cube theorem gives infinitely many free positions **per cell**. An injection into those positions reads back every bit of that cell. Equality of the whole cell holds in both directions. |
| 1096–1105 | [Local](src/Local.lean) · `L`, `Flat`, `clopen_basis`, `L_Fsigma`, `dense_interiors`, `flat_shrink` and [Relative](src/Relative.lean) · `Flat_iff_residual` | A countable clopen basis at zero gives a countable union of closed tests. Outside their interiors the tests lie in meagre frontiers. The open-subspace residual formulation is equivalent to ambient meagreness of the exception set. |
| 1106–1116 | [Local](src/Local.lean) · `nonflat_localize`, `nonflat_shrink`, `rectangle_local`, `avoid`, `coincidence_closed_empty` | Failure of flatness yields an interval and an open patch of meagreness. For E contained in D the equality rectangle compares (x,h) and (x+u,h−u) for small u in H(E). It forces local constancy at x. Coincidence is closed with empty interior in the actual product V × H(D). |
| 1119–1136 | [Plan](src/Plan.lean), [Protect](src/Protect.lean), [Fusion](src/Fusion.lean) · `Stage.initial`, `Stage.extend`, `Stage.Step.mark`, `fusion` | One clopen base patch serves every finite sum. Both the new patch and its translate lie in the prior patch. This preserves every previously imposed condition. One scheduled bit and a nonzero bit of the current translation are fixed throughout the new patch. |
| 1122–1136 | [Series](src/Series.lean) · `series_limit` and [Blocks](src/Blocks.lean) · `limit_reduction` | Compactness supplies g(x) with g(x)−Fₙ(x) in the nth patch. The finite sums Fₙ use a shift exactly when the input bit is nonzero. The base is g(0). The sums converge to g(x) after adding this base. Later shifts vanish on all earlier scheduled bits. Each output bit is continuous. |
| 1138–1153 | [Dichotomy](src/Dichotomy.lean) and [Flat](src/Flat.lean) · `flat_column`, `flat_cell`, `flat_uniform`, `flat_split`, `flat_plan` | Allocate a fresh singleton column. At the first use of each new cell, choose a row above all current cutoffs and all rows used so far. This recomputes a common bound per cell. A common neighbourhood at zero preserves every current value, and `small_nonzero` supplies a nonzero shift. |
| 1155–1180 | [Nonflat](src/Nonflat.lean) · `Nonflat.allocate`, `allocCol`, `allocCell`, `avoid_all`, `split`, `nonflat_plan` | Take a finite union of fresh column choices, then of interval witnesses. Finite successive open restrictions avoid each coincidence rectangle. Continuity separates all sibling values even for two different base points in the smaller patch. The singleton case uses the unique column. |
| 1182–1189 | [Ledger](src/Ledger.lean), [Placement](src/Placement.lean) and [Blocks](src/Blocks.lean) · `Placement.prepare`, `Placement.limit`, `blocks_reduction`, `limit_reduction`, `finish` | The finite supports persist on revisits. Different input cells get disjoint blocks inside their columns' finite, pairwise disjoint allocations. A first differing bit **within each cell** detects inequality on its block. Unassigned output cells are fixed. Finite disagreement transfers both ways by finite unions. A first global disagreement separates f-values in the nonflat case. |
| 1086–1089 | [Cube](src/Cube.lean) · `borel_of_continuous`, `continuousOn_range` and [endpoints](src/ConstantOrInjective.lean) | Compose the cellwise cube with the fusion map once. The continuous surjection from the compact domain to its Hausdorff range is a quotient map. Hence continuity of the composite gives continuity of f on the range itself. |

## Public main check

The [search record](receipts/public-main.log) identifies the checked main commit,
the source blobs and candidate files. No existing proof of this lemma was found.
The close result `eOne_restrict_nonmeagre` in the §9.4.8 file places one source
inside a nonmeagre set. It does not impose the range dichotomy on an arbitrary
Borel map. The other cube callers concern trace copies or prime-extension
column coding. The two book files containing both `ContinuousOn` and `InjOn`
concern finite budgets and degree laws. The self-reduction hits use primeness
hypotheses, and the columnwise hit concerns compact covers. This is a
source and statement review at the recorded revision. A different encoding
would not necessarily be found by a text search.
