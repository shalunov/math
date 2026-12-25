# §18.7.3: Common answers with homogeneous pairs

* [Generic equivalence](src/IUEndModel1873PrintedTests.lean): both directions with one copy serving all four fixed-answer conditions and all ordered-pair readouts. See the [generic crosswalk](Generic-scope.md).
* [Application to theories and their models](src/IUEndModel1873Models.lean): applies the real §5.1.2 type test on the same Friedman–Stanley ladder to the actual standard Borel space of countable models, including the passing-complete-extension case. The separate upper bound `I(T) ≤ᴮ Jₐ` is a hypothesis, not a consequence of the type test.

These are the [original statement and proof](https://github.com/shalunov/math/blob/19906570a6576e8ebbde522d9f895bc2702507f7/invariants-and-universality/Source/return.tex#L865-L891), including the application on lines 879–881. The pinned [printed sources](printed.tsv), [Lean version](lean-toolchain), [Mathlib manifest](lake-manifest.json) and [public/current-or-overlay module order](order.tsv) identify the exact dependencies and source hashes.

## Isolated namespace routing

Use exactly one source path per module in `order.tsv`. The two otherwise valid public input families declare overlapping names if loaded together unchanged. The [eight checked alternatives](namespace-overlay.tsv) use the package-specific `Interval1873Gregory` namespace where required; they are scoped to this proof and never replace existing public files. The [affected-source map](normalized.tsv) identifies these eight and the 30 unchanged public source importers that used the adjusted objects. In a replay, use this package's isolated dependency environment: do not load both physical versions of a given module, or reuse an unadjusted object for any of those 38 rows. No repository-wide build path is changed.

## Producer evidence

[Generic endpoint](evidence/generic/IUEndModel1873PrintedTests.log), [namespace normalization](evidence/generic/Normalize.log), [targeted namespace kernel check](evidence/generic/KernelNamespace.log), [model endpoint](evidence/models/IUEndModel1873Models.log), [targeted model kernel check](evidence/models/Kernel.log) and [model audit](evidence/models/Audit1873Models.log). The seven generic proof sources and the separate model source were checked under stock Lean 4.35.0 at trust level zero and targeted stock leanchecker. The final heads use only `propext`, `Classical.choice` and `Quot.sound`. Historical nonblocking lints are retained; the new model proof and audit were clean.
