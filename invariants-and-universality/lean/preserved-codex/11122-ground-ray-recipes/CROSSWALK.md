# Ground rational-ray recipes for a supplied map

Scoped prerequisite for §11.12.2, geo:l:random, Geometry-of-Measure-Extensions.tex lines 1382–84 at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

IU11122.ground_ray_recipes (src/IU11122GroundRayRecipes.lean, line 40) takes the actual graph g in one IU16410.ZFCModel, both full signed-cut carriers and their Rays, the exact signed rational pool Q and LocalRayBasis. The latter asks for a relative rational-open neighborhood included in the ray preimage at each point of that preimage. It does not supply choices of neighborhoods. This is the specific ray hypothesis used here. Full continuity is not derived.

1. IU11122OpenCatalogEnumeration uses signed_enumeration on the countable internal square. A strict pair produces its interval tag. Other pairs produce openPad. A diagonal gives padding and every ordered pair is reached.
2. IU11122RayIntervalGuard tests inclusion over the whole relative interval via dOpenTest, dLessQ and an actual graph edge at each source member. Failed tests give openPad. The choice is unique even on repeated tags.
3. IU11122RayRecipeRoster uses relate and select first on omega and the catalog, then on Q and the internal recipe space. Each evaluated event is contained in its ray by the inclusion test. A passing neighborhood is in the enumeration, which proves the converse.
4. IU11122GroundRayRecipes assembles A from Q to the recipe space and B from Q to b by internal composition with the existing recipe evaluator. OpenRecipeRun applies at each q. For every x, membership in B(q) is equivalent to x in X and q in g(x). The proof also identifies empty rays, handles repeated and padded positions, and derives Meas from the signed-ray generators.

The result is confined to this ground model. It gives no agreement witness, extraction from arbitrary measurability, extension-side evaluation, forcing preservation or numbered theorem.

## Verification

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The previous five unchanged modules are pinned at c6ff05a2f29e6f85bf09bec9d4ceab90073312e9. The immediately imported IU11122ClosedUnionTrace has Git blob aa70bfd0855835bb0ab164a4c6393639ec6574bb. All 342 frozen source and object identities and public paths appear in receipt/inputs.tsv. The reachable order has 333 predecessors and four new modules. receipt/new.tsv records the new sources and objects. Each module has a strict compilation receipt and an independent named leanchecker receipt. The heads, endpoint, and axioms inputs and outputs include all 15 new theorems and the axiom inventory covers 39 names. Original path-based verification scripts refer to the retained worker environment.

The portable package omits public predecessors and generated objects. receipt/manifest.tsv includes the four omitted object identities. INDEX/members.tsv inventories the portable originals including the manifest itself.
