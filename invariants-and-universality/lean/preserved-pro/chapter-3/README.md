# Gregory downstream results: §§3.4.3, 3.4.4 and 3.5.3

The new sources formalize the clique case, the changing-host pinning equivalence (including the simultaneous ordered version and the single-color obstruction), and both jump equivalences with the unrestricted negative conclusions. The [printed source](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/homogeneous.tex) is unchanged in the current manuscript.

Endpoints: [`GregoryClique.lean`](src/GregoryClique.lean), [`ChangingHost.lean`](src/ChangingHost.lean), and [`PinsArrows.lean`](src/PinsArrows.lean). The named literal-preorder convenience wrappers use the base Lean universe. See `classifiable_arrow_pins` and `ar_host_coloring` for the arbitrary-universe obstruction and pinning results.

The delivered source build compiled 509 modules, including 19 new ones. A separate Lean kernel pass checked 4,340 theorem constants with zero project axioms; no theorem was skipped. All 50 named axiom reports use only `propext`, `Classical.choice`, and `Quot.sound` ([new reports](receipts/axioms.tsv)).

Use Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the roots in `stock.txt`, build the [unchanged Gregory sources](../341/) in their listed module order, then the 19 modules in this directory's `order` into the same fresh project object directory, using this `src/` as the source root for the added modules. The original archive is already preserved separately and is not duplicated here.

Returned Chapter 3 archive SHA-256: `9b8665ef15acc169afcce50a40042ede384034a1f6a9db1461cfebff69e04805`.
