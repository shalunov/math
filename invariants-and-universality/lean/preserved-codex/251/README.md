# Eventual equality, §2.5.1

[Printed theorem](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/Least-Supports.tex#L1062-L1067), label `ls:idealprime` (original proof TeX blob `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`).
[`LS.IdealPrime.Transport251.printed_251`](src/IU251IdealPrime.lean#L27-L33) proves the whole [four-component conclusion](src/EventualEquality251.lean) for every analytic idealistic target on a Polish space, using the printed relative Borel ccc and Borel ideal-assignment test. For every Borel homomorphism from eventual equality or its countable power, there is a continuous injective self-reduction of the original source whose image maps into one target class. This gives both directed primeness claims. The source is the genuine per-column eventual equality of arrays of whole binary cells. There is no assumption that the target graph is Borel.

The sole new proof module supplies both original [§2.5.4 specializations](../254/src/IU254IdealField.lean#L14-L102) to the prior transport. The included earlier source also contains a separate conditional corollary declaration; this release gives it no new proof status or numbered credit.

## Exact closure and verification

[Original source and object order](source-order.tsv) identifies the 75 project modules, including 63 exact public sources (16 from the §2.5.3 lane, 47 from the §2.5.4 lane) and the 11 preserved exact local prerequisites. The final theorem file alone is new proof code. The §2.5.4 source-order Git blob is `61eba5350aeebbd5df384c828724a63add1ed6a5`.

Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [source-bound strict trust-zero command](receipts/strict-public.log), [original separate named stock kernel receipt](receipts/kernel.log), and [original expanded statement and axiom stdout](receipts/scope-axioms.log) all report exit zero. The endpoint uses only `propext`, `Classical.choice` and `Quot.sound`. The strict log only omits the original absolute search path; original SHA-256 `dfb9ea158e02f976aa7c3c92f1391072dbaa2dc728b66d19867554fa3969d58d`. Original source archive SHA-256 `41286f47aa13041a1e177be7dd6104db459e837be4fd54e801bbe899d6fa41b4`. Normal source, not object or archive bytes, is published. No publication-time rebuild is asserted.
