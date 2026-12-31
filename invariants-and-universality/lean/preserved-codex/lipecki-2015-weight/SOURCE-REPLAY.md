# Source replay and scope

The unnumbered application [Changing the base law](https://shalunov.github.io/math/book/?label=geo%3Aq%3Aweight) answers [Lipecki (2015), question following Example 2, p. 343](https://emis.de/ft/27424#page=13) affirmatively on the original algebras. For a finite positive charge on an included algebra of sets, weak compactness of its extension family implies the existence of a new base charge on the same algebra with an order-bounded extension family, affinely homeomorphic to the original in the Banach weak topology. The bound is a positive charge on the original larger algebra. Neither atomicity nor replacing the algebras is required. The checked `Lipecki2015.model` gives the stronger rank-preserving reciprocal reweighting and a bounding charge which extends the original law; `real_change`, the measurable-lift and multiplier statements implement the more general printed change-of-law argument. This supplement adds no numbered theorem coverage.

Original producer commit `33a62ff0` (short archive identifier), SHA-256 `bc73766c866ad1e23e38d4ed1a54de05b2515504d01d0bba36c8802a2d7e2da0`, manifest SHA-256 `bd5336fd73a4393ddee3d222503a8681b475beee4ea2b9de2af91364169010d4`. All 43 original manifest entries were independently verified. All eight upstream Git blobs were independently matched to the pinned monograph revision `cc47a8e7ab68f356b21c8cac6a9b13d6f0162107`. All six isolated `LRDonor` files were checked against their exact public source ranges and the documented import adjustments and namespace closure, with no new mathematical body changes. The preserved receipts report 18 scoped new-module kernel replays returning zero and 42 stock-only axiom checks. No independent new Lean run was performed; compiled objects are not supplied.

The original replay needs an already compiled matching Mathlib checkout (`56a005855ea17e0b0958f73ec801ae140b0a1679`), Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), and the existing exact `Solution.olean` and `MeasureGeometry.olean` objects recorded in `receipts/Environment.txt`. Set `LEAN_BIN` to the directory containing the Lean binaries, `MLROOT` to the compiled Mathlib checkout, and `WARM` to the directory containing the two prior object modules, then run from this directory:

```bash
sha256sum -c SHA256SUMS
mkdir -p build/LRDonor build/Lipecki2015
bash lean-local Smoke.lean
bash lean-local LRDonor/Concentration LRDonor/GeneratingObservations LRDonor/FiniteSimplex LRDonor/RecoverableLabels LRDonor/OptimalDomination LRDonor/MeasureSigmaJoin
bash lean-local Regular Weight Change Approx Action Continuity Family Affine Model Setwise Variation Norm Multiplier Weak Lifts Probability Bounded Answer
bash lean-local Client.lean
bash lean-local checker
```

The launcher compiles the six exact isolated extracts and 18 new application modules using compiled foundations; it does not rebuild Mathlib or the two existing donor modules. The `verify-donors.py` helper independently compares slices against the pinned public `lean/measure` source directory. Avoid importing a slice and the full original module together. `receipts/Client.txt` contains the exact checked endpoint types and axiom reports.
