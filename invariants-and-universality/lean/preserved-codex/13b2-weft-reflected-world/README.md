# §13.B.2: checked reflected-world partial

[`IU13B2.Dyadic.InternalTree.Loom.reflected_consistency`](src/WeftReflectedWorld.lean#L49) proves relative consistency from existence of a model with a Woodin cardinal. The common final model retains a Woodin above its `ω₂` and has Assertion I, dyadic agreement and actual reflected intermediate forcing systems. The shorter models over those stages have generics and the checked trace results under the specified graph tests and assignments.

This is not the full printed §13.B.2. The final and shorter-stage witnesses are separate. Internal sharp preservation, arbitrary-candidate shortening and final determinacy remain open.

The 270 exact reachable proof modules were compiled with warnings as errors and checked separately by the named Lean kernel checker. The original compiler, named kernel, statement and standard-axiom records are in `evidence/`. See the terminal [strict record](evidence/14/receipts/ReflectedWorld-strict.log), [named kernel record](evidence/14/receipts/ReflectedWorld-kernel.log) and [statement record](evidence/14/receipts/ReflectedWorldStatements.log). No compiler objects are included.

[Ordered provider parts](ORDERED-PROVIDERS.tsv.parts) give the full 1,040-module order, including 770 unchanged immutable public sources. The [direct imports](evidence/14/pins/direct-imports.tsv) record the actual edges; two historical phase rows abbreviate that list. The [Mathlib roots](evidence/14/pins/mathlib-roots.tsv) refer to [Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with Lean 4.35.0. [Original checkpoint provenance](ORIGINAL-PROVENANCE.tsv) records content identities.
