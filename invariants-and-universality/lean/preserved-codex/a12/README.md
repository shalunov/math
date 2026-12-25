# Appendix A.1.2: Borel partitions from a hyperfinite exhaustion

[`GH.profile`](src/GH/Profile.lean#L113) formalizes [the printed lemma](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-appendix.tex#L32-L126), label `new:app:gh61-profile`, TeX blob `9723d891f3365099084ad9d24dfa64a6b5ee5531`.

For a locally finite hyperfinite Borel graph, one Borel map to Baire space defines the original sections by infinitely many coordinate comparisons. For every positive integer radius, there is a jointly Borel four-colour partition of those sections whose within-colour chain classes are finite. Chains use the **ambient** graph distance, not the distance in the graph induced on a colour. The proof does not assert a uniform class-size bound.

`GH.Exhaust` takes precisely an increasing finite Borel equivalence exhaustion of reachability. The proof establishes the actual enlargement and Borel projection used in the argument; neither is an added assumption. This package does not claim the preceding A.1.1 hardness theorem.

Use the isolated [source order](source-order.tsv) with `src` as its logical root (`GH/Foo.lean` is `GH.Foo`). Its only external imports are stock Mathlib modules. The [book toolchain](../../lean-toolchain) and [dependency lock](../../lakefile.toml) are unchanged. Nothing is added to the aggregate build.

[Source hashes](SHA256SUMS) · [Recorded compiler and kernel checks](verification.md)
