# Eventual membership in ideals, §8.2.3: transitive-model interpretation

This package records a supplementary proof component. The [numbered-result proof index](../../Recent-coverage.md) links the complete theorem and its verification.

[Printed statement and proof](https://github.com/shalunov/math/blob/f69dd683a549d4c7f792e6fa788f99b132173f5b/invariants-and-universality/Source/InvariantChoice.tex#L208-L220): given an arbitrary, not necessarily Turing-invariant assignment $I(x)$ of Turing ideals, if every real eventually belongs in degree to $I(x)$, then the degree of $x$ belongs to $I(x)$ on a cone.

The checked endpoint is [`IU823.printed_eventual_membership_8_2_3`](src/IU823Final.lean#L12-L36). The declaration uses actual reals and degree classes **inside each supplied transitive set model**. It keeps the original ideal hypotheses and an internally coded graph of the assignment. Payoff sets, strategies, plays and the two output reals are interpreted in the same model. Its AD assumption is internal: only model-coded payoff sets and plays are quantified over. It does not assume determinacy in the ambient classical Lean universe or apply any ambient-AD theorem from the dependencies. This component does not assert model existence or the arbitrary-model interpretation.

[Ground definitions](src/IU823Ground.lean#L15-L48) give the transitive model's actual omega, membership-fragment clauses, Separation and functional Replacement, and the internal natural-play game. The proof constructs the game, eliminates a winning strategy for the first player by a shared tape construction, and obtains a cone from a winning strategy for the second via two compatible plays.

## Original source-bound verification

* Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* [Source order and exact SHA-256](verified/source.sha256): 19 unchanged original proof modules. [Provider manifest](providers.tsv) identifies 47 unchanged public inputs by repository path, Git blob and SHA-256. The only direct external imports are `IUMembership`, `IUCore` and `IUPrintedDegreeLaws855Fused`.
* [Original trust-zero build and separate kernel run](receipts/verified-public.log): 19 module builds and 19 separate named stock kernel replays, all exit zero. Its former absolute build-directory prefix was normalized; the original raw log SHA-256 is `404597782c73ca70af859e519830de5bddd8c44283432196ae0c4035cf21c1e5`. The two original warnings are for the retained, unused ideal domain and nonemptiness binders. They are preserved in the [unmodified endpoint compiler output](verified/build/IU823Final.log).
* The independently elaborated [controller](IU823Controller.lean) and [original output](verified/controller.log) check the full type and 247 source declaration reports. The introduced endpoint uses only `propext`, `Classical.choice` and `Quot.sound`.
