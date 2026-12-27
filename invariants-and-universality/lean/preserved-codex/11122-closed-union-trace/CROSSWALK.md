# §11.12.2 · Countable unions of closed rows and their complements

This is a finite-depth code construction toward line 1384 of Geometry-of-Measure-Extensions.tex, geo:l:random, manuscript blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. It concerns a supplied internal sequence Q of actual rational-open recipes.

## Endpoints

IU11122.rational_layer_trace at src/IU11122RationalLayerTrace.lean L77 takes the ground OpenBook and the whole internal recipe space R, with Q a map from omega to R. It constructs the fresh extension book on the supplied full extension signed space. Both carriers are exactly the signed cuts of the respective models, with their own Rays. IU11122.rational_layer_trace_with_books L38 accepts both genuine books. IU11122.closed_union_trace at src/IU11122ClosedUnionTrace.lean L45 also constructs the ground map space when Q comes with a possibly smaller typed range. The last part of receipt/endpoint.stdin checks both endpoints on the actual FairProduct presentation and generic.

For all ground x in S, membership of the checked point in each fresh open row and each fresh closed row is equivalent to membership of x in the corresponding old row. The same equivalence holds for the F-sigma union F and the G-delta intersection J. The formulas are relative to the whole signed carrier of each model.

* IU11122RecipeEvaluator L13–75. RecipeSpace is the full map space. RawRecipeValue uses RawEventList and CodedUnion. Its definability proof and exact EventList plus UnionSeq equivalence give a single internal relation. The event graph and its union are unique. Bounded selection constructs one unique evaluator graph t on all recipes.
* IU11122RationalLayers L13–112. Internal composition with Q gives A. A definable relative complement graph on the sigma algebra gives B. The internal union of B gives F. The complement of F gives J, with the explicit all-rows test. All events live in that model's sigma algebra. The all-full-open case is local to each model.
* IU11122RecipeRosterCheck L20–80. The checked old recipe space is included in the extension's full space. Both internal omega indices and every checked tag application are aligned. Uniqueness identifies the actual selected values with the ones in supplied_open_book_trace.
* IU11122RationalLayerTrace L19–85. The fresh evaluation has its own full domain and new event graphs. The closed union comparison recovers an old index for each extension witness. Relative complementation gives the intersection comparison.
* IU11122ClosedUnionTrace L17–59. Equal recipes produce equal open and closed rows separately in both models. Even one all-padding row makes the closed union the entire carrier and the intersection empty in each model.

The transfer concerns syntax and old-point membership only. The result gives no equality of checked event graphs with new interpretations, no arbitrary Borel recursion or extraction from measurability, no agreement, no nullity or outer-measure transfer and no forcing preservation or whole numbered theorem.

## Source and audit

The direct predecessor is IU11122RationalOpenTrace, Git 8bbc8d589184170b517137f67183f2f910665923 at shalunov/math 11cd87e904fa6bb0fc6bb03a235f9206fd6d0648. The 337 unchanged providers in receipt/inputs.tsv are identified by commit, path, source and object digests, imports and reachability. receipt/order.txt lists the 328 reachable providers followed by the five new modules in modules.txt. The new sources total 19,635 bytes. No predecessor was rebuilt.

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned in the stock records. check.py records trust-zero compilation with fatal warnings, kernel checking enabled and both implicit options disabled, followed by a separate named leanchecker replay per new module. export.py records the 61 declaration audits including all 18 theorems and expanded endpoint checks. inventory.py verifies and binds the original files and receipts. The portable member index covers the original manifest and all portable files. Unchanged public providers and compiled objects remain identified by hashes and are omitted from the package.
