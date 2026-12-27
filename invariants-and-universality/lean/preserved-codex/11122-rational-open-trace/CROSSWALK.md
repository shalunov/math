# §11.12.2 · Rational-open recipes at checked old points

This is one code layer toward the second sentence of Geometry-of-Measure-Extensions.tex line 1384, geo:l:random. Manuscript commit 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

## Endpoint

IU11122.rational_open_trace at src/IU11122RationalOpenTrace.lean L61 works for the actual extension P gen and check P gen of an arbitrary IU11121 forcing presentation. The last section of receipt/endpoint.stdin also checks its application to the original FairProduct presentation and generic. The inputs are the exact signed-cut carriers and Rays of the ground and extension, a ground OpenBook (including OpenCatalog), and a ground map p from internal omega to its catalog. The result builds a fresh extension OpenBook and two interpretations of the syntax, each with its own internal event graph and measurable union. For every x in the ground carrier, the checked x belongs to the new union exactly when x belongs to the ground union. IU11122.supplied_open_book_trace L39 gives the same comparison with an arbitrary genuine extension book supplied.

* IU11122OpenSyntaxCheck L17–80. Ordered pairs and tag one are preserved. Both raw rational codes of every valid extension pair come from the ground by signed_old. The signed order comparison gives the exact LessQ equivalence for typed endpoints. This proves equality of catalogs. Only the map of tags crosses by check_map. All extension omega indices are accounted for.
* IU11122OpenTagTrace L19–64. The strict upper witness is a smaller rational outside the cut. Recovering this rational and transferring membership and strict order gives both directions. Padding decodes to the respective empty event. Each old signed cut remains in the extension's full signed carrier.
* IU11122OpenRecipeRun L14–83. Each interpretation uses make_event_list and union_event internally. The union has a literal formula for every point in the interpreting model. Comparisons at positions preserve duplicates. For a witness of union membership in the extension, old_members at omega recovers its original index.
* IU11122RationalOpenTrace L19–68. OpenRecipeTrace records catalog equality, the two event graphs, the two measurable unions, all tag and position comparisons, the old-point equivalence and the all-padding result. Only syntax is identified across models. The extension events can include new points.

This result does not reinterpret general Borel codes, derive a recipe from an arbitrary measurable map, or establish agreement, nullity, outer-measure preservation, or the full numbered lemma.

## Provenance and verification

The previous checked source IU11122RetainedPositionLookup (Git 627a040c474da230b60fd90621e2eca672c23a39) is public at shalunov/math 292f928f20093eb5ca3bfe32515597ecd2d189cc. IU11122OpenCatalog (dae07560d6ebef7dfe49869d5fc2d29957d53a95) and IU11122OpenDecoder (69df8ce7374dcc320e5a5742777f112678642337) are pinned at d1bcd2cfe349c638cb6708fbb4958cd7e76aa408. No prior module was rebuilt.

The 333 frozen inputs in receipt/inputs.tsv carry exact public paths and commits, source and object hashes, imports and reachability. receipt/order.txt gives the 324 reachable predecessors followed by the four new modules in modules.txt. The new sources total 13,575 bytes. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned in the stock receipts.

check.py records strict trust-zero compilation with fatal warnings, both implicit options disabled and kernel checking enabled. A fresh leanchecker process replayed each new named module. export.py records the 38 declaration audits and expanded heads, including explicit endpoint audits of all 17 theorems. inventory.py verifies the original files, receipts and objects in the original workspace and binds them in receipt/manifest.tsv. Public predecessor sources and compiled objects are omitted from portable delivery. Their hashes remain in the inventories. INDEX/members.tsv lists the exact portable files including that original manifest.
