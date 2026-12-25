# §5.1.2: The type test

[`IU.Ch5.ind_test` and `IU.Ch5.ind_test_extension`](src/Corollary512.lean) formalize the original sufficient test for the Friedman–Stanley jump to reduce to isomorphism of countable models, at every positive countable height. The proof includes the Marker, successor and limit branches. The extension result applies to an incomplete theory through a complete extension passing the test; it does not assert a general Marker theorem for incomplete theories.

Printed source: [`ind:test`, lines 111–139](https://github.com/shalunov/math/blob/6719071f005f8d9ae67db861c070d963ec04c29b/invariants-and-universality/Source/Independent-Classes.tex#L111-L139). See the [statement-to-Lean crosswalk](Crosswalk.md).

The [source order](source-order.tsv) points to the 25 new proof and audit modules, the 27 unchanged modules from [§5.1.1](../511/README.md), and four exact public imports. The [source checks](receipt/source-checks.tsv) record the corresponding Lean 4.35.0 exits and producer log hashes. The checked [terminal](receipt/logs/Corollary512.log) uses only `propext`, `Classical.choice` and `Quot.sound`. [Test512](receipt/logs/Test512.log) has one nonblocking style warning. These receipts do not record a separate leanchecker or an explicit trust-zero flag.

For the unchanged public `TauKU` dependency, see its [upstream attribution and Apache-2.0 license](../../marked/PORTING-TauCeti.md).
