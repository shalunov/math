# Guarded extension evaluator for ground rational-ray recipes

Scoped step toward §11.12.2, geo:l:random, Geometry-of-Measure-Extensions.tex lines 1382–84 at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

IU11122.guarded_ray_extension (src/IU11122GuardedRayExtension.lean line 50) uses the given presentation and generic. IU11122.fair_guarded_ray_extension (line 73) specializes it to the actual fair product random order. The ground input is GroundRayRecipes, which includes measurability and hence typing of g. The ground source has its rational-ray sigma algebra. Both models supply the exact signed-cut carriers. The extension supplies its own two rational-ray sigma algebras. Q is the full ground signed rational pool.

1. IU11122RayEventRows constructs the unique raw row by internal separation, selects its graph into the power set of the pool and proves membership-cylinder measurability. Outside the pool the test is false.
2. IU11122SignedRowGuard tests hit, miss, roundedness and downward closure on the internally enumerated full pool. It selects a total output using the actual signed carrier and proves measurability by a guarded ray test.
3. IU11122RayTableDecoder bundles the graph, measurable validity, correct rows and fallback at a supplied genuine signed zero.
4. IU11122CheckedRayTable identifies the checked pool with all extension signed rational codes. The checked recipe map is retyped by inclusion into the new recipe space. A fresh open book and evaluator on the entire extension source give the actual event map B'. Uniqueness identifies the separate evaluations in the supplied-open-book trace. For every old q and x in their carriers, check x lies in B'(check q) iff q lies in g(x).
5. IU11122GuardedRayExtension checks the zero cut obtained in the ground. The raw row and checked old output are both subsets of the checked full pool. Extensionality gives their equality, signed cut transport proves guard success, and the total extension map therefore agrees with the checked old output at every old input. New invalid rows take that same signed zero.

No new continuity assertion, agreement witness, named-function composition, arbitrary Borel code extraction, measure transfer, preservation or numbered conclusion is included.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The four immediately preceding modules are frozen at 2c4fe9cbac280fe6be8ca075d26797e9418a9f16. The direct predecessor IU11122GroundRayRecipes has Git blob 2f7efa94643ae9d071341eb3eade005eb30d8573. receipt/inputs.tsv records 346 unchanged public source and object identities and upstream paths. receipt/order.txt lists the 337 reachable predecessors and five new modules. receipt/new.tsv records their source and object identities. Strict trust-zero compilation and separate named leanchecker receipts are per new module. Expanded endpoint and heads inputs and outputs include all 15 new theorems. The axiom inventory covers 52 declarations.

The portable package omits public predecessors and generated objects. The original receipt/manifest.tsv retains the five omitted object identities. INDEX/members.tsv covers all portable originals including that manifest. Verification scripts use paths in the retained worker environment.
