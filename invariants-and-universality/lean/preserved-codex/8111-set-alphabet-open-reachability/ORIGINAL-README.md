# §8.11.1 — Open reachability on a model set alphabet

This archive contains the scoped reachability proof on the existing IU8111DC.TreeGame.Tree and its application to Challenge.Pruned.res. It addresses one dependency of the ZF+DC discussion in InvariantChoice.tex at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. The result leaves the later closed-payoff cover, general Borel determinacy, and the lower inequality open.

## Results

All three heads in src/R8111Result.lean are in IU8111DC.TreeGame. The Git blob is a0864d84fae0ba38e282c376b36548a362a8ab0d.

* Line 20, set_open_reachability. Given an arbitrary model, tree, goal subset, reacher side and the internal well-ordering principle, the result supplies the stabilized table, attractor and rank graph. The two cases give a legal descending strategy forcing a hit or an internally pruned defensive subtree on which all paths avoid the goal.
* Line 35, relative_set_open_reachability. The relative model obtains its choice field directly from Packed.origin.
* Line 47, residual_open_reachability. Both turns are translated at the exact internal prefix length. A goal is intersected with the residual nodes. On each residual path this preserves all hits. The outside case gives Challenge.Second on the original tree, with the exact stem and avoidance on every Body path.

## Construction

R8111Support separates the supported cells inside a product of an ordinal and the set of histories. R8111Stages proves recursion, uniqueness by the least differing row, and the initial, successor and limit laws. R8111Ranks uses Foundation to find first entry and Replacement on T.nodes to bound all entry ranks by the union of their successors. R8111Stable supplies two equal successive rows, a graph with domain T.nodes, first-entry readback in that same table, closure and strict decrease at unhit nodes. Outside ranks default to the empty ordinal.

R8111Select uses internal choice only for an ordinal indexing of T.alphabet. Its least eligible move is a legal default at hits and outside the attractor. R8111Play applies the existing Reach.no_descent to the definable sequence of ranks along cuts of an adhering path. R8111Defense constructs the subtree of histories with every prefix outside, without a choice hypothesis. R8111Stem proves parity translation on model omega and inclusion of the full stem by internal induction. R8111Residual uses Pruned.path_iff and the exact original Body, OpponentAll and Second predicates. No standardness or external well-foundedness is assumed.

## Source and verification

The complete import order is source-order.tsv. The first 298 rows of data are the immutable public providers from shalunov/math, also recorded in inputs/imports.tsv with commit, path, Git blob, direct imports and SHA-256 of source and checked object. The next ten production modules and the final audit have revision new and are present in src/ and build/. The only direct frozen import is H8111Shell at 544d14c6a82150b206be185db783e27610920b81, blob 4e41797d606488c2bc25a5721ddab34ca8916bce. The prior game sources are at 3bbc10d46846f9fd5b632dd3dac03e15ec355723. The rows with other commits specify the rest of the exact closure. No additional private source is required. The two challenge manifests in inputs/ are unmodified prior evidence. No prior audit is imported.

The frozen provider sources and objects were matched by hash, with the result in inputs/match.log. No old proof was rebuilt. The toolchain and manifest are in inputs/. Lean 4.35.0 and leanchecker are the stock binaries listed in 821-toolchain.txt. The project Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. The new module chain starts at the original challenge import and uses no additional package.

order.txt lists the 11 new modules. For each module m, check ran Lean with --trust=0, warningAsError, autoImplicit=false and relaxedAutoImplicit=false. The separate verify command ran leanchecker --verbose on that module name. logs/<m>.log contains the original strict output, empty on success for production files. logs/<m>.kernel.log contains the named kernel replay. receipts.tsv binds the successful exits, object, source and both logs. The scripts refer to the original local layout in env.

R8111Audit prints the endpoint types and selected definitions. declarations.tsv and axioms.tsv cover all 95 explicit definitions, structures and theorems plus 15 structure fields. The 71 theorems include the three endpoint heads. The exact transitive axiom reports for these heads are at lines 578 through 580 of logs/R8111Audit.log. They use only propext, Classical.choice and Quot.sound.

SHA256SUMS covers all archive members except itself.
