# Invariants and Universality, §3.5.2: Exact growth at a jump

- [Lean endpoint](src/PinsWeak352.lean): `Pins.printed_pins_weak`
- [Printed statement and proof](https://github.com/shalunov/math/blob/f2549aad5ede5510f0d96c8c8758406e9701f115/invariants-and-universality/Source/homogeneous.tex#L339-L401)
- [Source order](final/additions.tsv) · [Compiler checks](final/checks.tsv) · [Axioms](final/axioms.tsv) · [Endpoint log](final/logs/PinsWeak352.log)

For an arbitrary standard Borel equivalence relation, the result counts the actual virtual classes of its jump and gives the exact support bound. It identifies the pinned cardinal when the original virtual-class cardinal is uncountable, including singular cardinals. It proves failure of Borel weak compactness of the jump when the support bound is strictly smaller, in particular for pinned relations with uncountably many classes; and failure at every finite iterate from the second on for relations with infinitely many classes. `Pins.raw_cardinality`, `Pins.raw_strict`, and `Pins.raw_sharp` identify the generic-read formulation with the original regular-open names, including the lower witness against every equivalent presentation.

**Recorded verification:** Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 18 new modules exited successfully, with no warnings. All 55 recorded probes reported only `propext`, `Classical.choice`, and `Quot.sound`. The recorded combined endpoint ran in 4.195 seconds. Publication checked the archived source hashes, recorded receipts, and the 465 unchanged dependency sources; it did not rerun Lean.

Keep this `src/` as a distinct module root. The build uses 447 unchanged public sources (pinned in [the §3.5.1 source inventory](../pins351/pinned.tsv)) and [the 18 exact §3.5.1 modules](final/prior351.tsv). With those same project objects and pinned packages on the Lean path, use the [new module order](final/additions.tsv) for this package. No compiled objects are included.
