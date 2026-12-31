# Source replay and provenance

This package preserves all original Lean source files and textual verification records without alteration. It proves the unnumbered section `geo:q:section` (Continuous extension operators) from the measure-extension chapter, including the explicit negative finite–cofinite/even-event example and general Stone-section criterion. It adds no numbered theorem to the monograph coverage count. The printed source is pinned in `receipts/Source.txt`.

The original producer archive commit was `3a9f472d34779842ebc1f915280b34f2c0010b3d`. Its SHA-256 was `d6124be15393c26e59ae7e9374cc56493eef5e51ee1d0788447e8f2fd94587e3`; the original `SHA256SUMS` is `434a4ab67b5c51ba324c8003b9096f3ce06b52cb0f3068140a71245a449d2e02`. All 22 listed bytes were independently matched. The original receipt reports 12 scoped module kernel replays and 38 named stock-axiom checks. This is source-only preservation, not an independent new replay. No compiled objects are distributed. The original compiler and Mathlib pins are Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

To reproduce using an existing compiled checkout of that exact Mathlib revision and Lean installation, set `MLROOT` to the checkout and `LEAN_BIN` to the directory containing `lean` and `leanchecker`, then run from this directory:

```bash
sha256sum -c SHA256SUMS
mkdir -p build/Lipecki
bash lean-local Smoke.lean
bash lean-local Stone Topology Algebras Traces Dual Obstruction
bash lean-local Section Restriction Support Criterion Signed Events
bash lean-local Client.lean
bash lean-local checker
```

The proof uses no monograph imports. The recorded object hashes refer to the producer environment, not newly generated objects. The relevant checked heads are in `receipts/Client.txt`: `Lipecki.section_criterion`, `Lipecki.base_event`, `Lipecki.literal_answer`, `Lipecki.after_prop_4_6`, `Lipecki.no_simultaneous`. Positivity is essential; `Lipecki.Signed.signed_extension` and `Lipecki.Signed.fails_positive` show that a continuous signed extension does not contradict the result.
