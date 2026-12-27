# Checked quotient bridge for §6.3.1

[`supportGraphForRectangles`](IU631QuotientDock.lean) identifies the existing nominal support and graph quotients of §§6.3.2–6.3.3 in the same arbitrary internal model. `supportGraphTagged` constructs the actual tag-preserving product bijection on every internal tag set. The proof uses no representative choice, external standardness, or internal AD. It does not assert the full §6.3.1 product theorem.

[Exact §6.3.3 imports](PUBLIC-633-ORDER.tsv), [unchanged §6.3.2 requirements](../631-omega-products/PUBLIC-ORDER.tsv), [named stock kernel](named-kernel.log), and [fresh standard audit](fresh-import.log) record the checked nominal source graph. Only filesystem prefixes in the historical object list were relabelled.
