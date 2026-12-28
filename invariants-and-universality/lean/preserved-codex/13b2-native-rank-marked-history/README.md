# §13.B.2: the original rank model's marked hierarchy

Checked partial proof for the rank-model part of the concrete upper bound.

* [Original bounded parameter coding](src/SharpActualRankRootCode.lean): for each actual set of the original inaccessible rank model, construct the original marked ordinal tape below that rank and recover the set (and its roster and carrier) in its literal marked constructible class.
* [Literal marked Def](src/SharpActualRankDefStep.lean): the intrinsic and ambient models use the same complete parser stock, assignment and child graphs, actual truth table, and output subsets, including the empty base.
* [The actual marked hierarchy](src/SharpActualRankConstructibleLimit.lean): for a fixed mark in the original rank model, its full intrinsic marked constructible class agrees, on the same sets, with the actual ambient marked level at the inaccessible cutoff. Rank inclusion is not assumed elementary.

No existence of a sharp, preservation of arbitrary sharps, determinacy, or proof of the whole numbered result is claimed.

## Replay

Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [axiom audit](receipts/AXIOMS.txt) of the eight relevant heads uses only stock axioms: `propext`, `Classical.choice` and `Quot.sound`. Its [replay source](receipts/AuditSharpActualRankPublic.lean) is separate from the production modules. All nine modules passed strict `lean --trust=0 -DautoImplicit=false -DwarningAsError=true` and an independent named `leanchecker --verbose` replay. [Source order](SOURCE-ORDER.txt), [reference receipts](verification.tsv), and [exact direct public providers](PUBLIC-FRONTIER.tsv) are listed separately.

Use the original providers already public at `a42b4a3e26960f3325bb33625b6ef57bf2866e8b`, retaining their exact modules and import order. Their full ordered closure is recorded in the [previous marked proof](../13b2-native-marked-forcing-and-attempt-copy/SOURCE-ORDER.txt) and [its verification](../13b2-native-marked-forcing-and-attempt-copy/README.md). Compile these nine modules in the given order with the compiled provider paths and this scope's object path on `LEAN_PATH`, then run the named replays. The source order and provider manifest are the build inputs, not the receipt hashes.
