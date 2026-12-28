# §13.B.1: Complementary projections in the original Lévy collapse

Checked partial of the [monograph](../../../Invariants-and-Universality.pdf), with no additional numbered-result credit.

- [Exact two-sign complementarity](src/IU13BNativeMSOriginalExactLevyNoGap.lean#L17): for the same original payoff and its complement, from their original `Two` codes and the stated Woodin and measurable hypotheses, construct a single grid and two fixed ground ordinal projections. In the original model they realize the two signs on the original reals. In every generic extension by the actual original δ-Lévy collapse, neither a missing pair nor an overlap occurs for their literal check-images.
- [Typed version](src/IU13BNativeMSOriginalExactTypedLevyNoGap.lean#L17): retains the original ordinal-tree typing for those very same two projections, with no change in the payoff or extension.

The proof constructs the original and receiving-model weak complement banks and compares the same frozen numeric codes. It does not produce a winning strategy for either Wadge game, close the game/iteration argument, or establish the full §13.B.1.

## Verification and reproduction

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every one of the 237 new sources has a strict trust-zero check. The [verification table](verification.tsv) distinguishes 220 independent named kernel replays from the 17 strict-only sources. Both entry points passed independent named replay and their [axiom audits](receipts/) report only `propext`, `Classical.choice`, and `Quot.sound`. No compiled objects or scratch files are included.

The exact [source order](SOURCE-ORDER.txt) lists the 4,069 project modules. For each name, select its exact bytes from the [new files](NEW-SOURCES.tsv), then the [additional previously public files](ADDITIONAL-PUBLIC-SOURCES.tsv), then the immutable [earlier frozen-game inputs](../13b1-native-frozen-game-projections/README.md) and the reflected-obstruction source tables named there. All previous files are at base revision `d09ecf3dfa1332dbdb50c3e6f020b6ea0d28e18c`; the [public frontier](PUBLIC-FRONTIER.tsv) records the literal direct imports reused by the new sources. The existing pinned objects can be reused by nominal module name. For a fresh replay, place the listed files as `<module>.lean` in one directory, put it and the pinned Mathlib objects on `LEAN_PATH`, and compile in that order with `lean -j 1 --trust=0 -DwarningAsError=true -o <module>.olean <module>.lean`. Run `leanchecker --verbose IU13BNativeMSOriginalExactLevyNoGap` and `leanchecker --verbose IU13BNativeMSOriginalExactTypedLevyNoGap`. The records describe the verified warm replay, not a hosted cold build.
