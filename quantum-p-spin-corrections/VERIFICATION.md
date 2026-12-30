# Verification

**Statement:** `Paper3.StrictThermalPressure`, defined in [Gaussian.lean](src/Paper3/Gaussian.lean#L68).  
**Proof:** `Paper3.Pass6.strictThermalPressure`, in [Pass6StrictThermalPressure.lean](src/Pass6StrictThermalPressure.lean).

The checked statement covers bounded quenched expected pressures, the volume limits specified in the paper, and all four coefficients of the three strict-regime expansions. The separate comparison in [TransferDistinct.lean](src/Paper3/TransferDistinct.lean) transfers the fixed-order volume envelopes between the ordered and distinct-index definitions. It does not establish a joint volume/order limit.

Historical independent replay:

- Lean **4.33.1**, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**.
- The exact final theorem passed stock `leanchecker`. Its transitive axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. It contains no `sorryAx`.

`src/SHA256SUMS` pins the intermediate 4.35 port sources; `CURRENT-PORT.tsv` supplies the subsequent changes (see the README for both immutable revisions). `modules.txt` lists their dependency order. The standalone replay command is in the [README](README.md). Some parts of the checked proof, including second-moment and shorter-circle bounds, take different routes from the written proof.

## Original Lean 4.33.1 release-package check

The release replay script was exercised in a new build directory. It checked source and object hashes for 370 previously verified dependency objects, re-elaborated the exact final theorem from the shipped source, and independently replayed the result with stock `leanchecker`. A full source-only rebuild without those prior project objects is a separate check.

## Lean 4.35.0 Palomar preflight

The historical verification above refers to the immutable initial release. This snapshot updates module headers, imports, and affected proof syntax for Mathlib API changes, without changing the theorem or mathematical proof. `SOURCE-PORT.tsv` records both source and proof-body hashes. The pinned checker independently compares `Challenge` and `Solution` using `comparator.json`. The [hosted Lean 4.35.0 preflight](https://github.com/shalunov/math/actions/runs/50508214852) completed successfully at commit `30d016d84c7d0cf97326d2d80223f24ce1ece538`, using the pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. This mechanical preflight is not a Palomar registration or editorial verdict.
