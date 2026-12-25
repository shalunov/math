# §15.3.6: Tensor universality over countable principal ideal domains

[`PIDVariant.uni_variant`](PID/Endpoints.lean#L76) proves both tensor-universality results in [the printed variant](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L405-L420), label `uni:variant`, for every countable principal ideal domain, including fields. The theorem retains the original separate guest and host bounds, ordinary and pure embeddings, the signature-preserving thresholds, and the simultaneous finite/countable tensor-family scope. [`variant_minima`](PID/Endpoints.lean#L57) proves attainment of the indicated host numbers. The group assertions of the earlier theorem are not extended here.

The actual fraction-field and bounded torsion arguments are included. The explanatory residue assertion is qualified as follows: the linear embedding of `R/(c)` into `K/R` requires `c ≠ 0`; for `c = 0` use the field `K`. The [checked residue statement](PID/Variant.lean#L8) does not add a hypothesis to either universality theorem.

Use this directory as an isolated source root, with `PID/Variant.lean` as the umbrella. Its only external build dependencies are pinned stock Lean and Mathlib. The order in [modules.tsv](modules.tsv) is topological, with direct edges in [imports.tsv](imports.tsv); no other book proof module or same-name replacement is needed.

[Printed-scope crosswalk](CROSSWALK.md) · [Fraction and torsion details](FRACTION.md) · [Recorded verification](verification.md) · [Source and receipt checksums](SHA256SUMS)
