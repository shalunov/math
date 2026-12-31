# Proper lower pairs recover exact inverse rectangles (A.4.7)

The Lean declaration [`Directed.Resolution.proper_lower_pairs`](src/Directed/ProperLowerPairs.lean#L33) formalizes the printed theorem in a represented membership model satisfying AD and DC. It assumes ordinary degree maps, a double-jump lower bound on the lower map on a cone, and the translated image law at the fixed parameter. The conclusion supplies the composition, an exact ordered inverse rectangle at sufficiently high bases, and the simultaneous observation clause. One Borel sampler and positive width function precede the lower cut and base parameters. Proper lower rows have exact meets and joins, with undefined decoding within a row, exact recovery of both original vertices between distinct positions, and recovery of the ordered records on cross pairs. It does not assert that the record decoder is Borel, or that Martin's conjecture is solved.

The package preserves 614 Lean modules (53,020 lines) and identifies the 16 direct non-stock imports in [Public-imports.tsv](Public-imports.tsv). The toolchain used for the original checks was Lean 4.35.0 with Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The original Directed checks reported 474 modules, 3,957 declarations including 2,832 theorem declarations, and 2,166 distinct named theorem checks. The final six modules reported incremental kernel checks of 17 declarations including 11 theorem declarations. The main theorem's axiom check reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Source verification

Run from this package directory:

```bash
bash check_a47.sh
```

This verifies the exact source digests listed in [Source.sha256](Source.sha256). The [Source-order.tsv](Source-order.tsv) manifest also records the Git blob identifiers and nominal module order. It does not invoke Lean or replay proofs. In particular, the existing-proof transport in `Inverse.Fresh` requires the corresponding checked proof expressions as additional inputs. The package is source preservation, not a standalone replay distribution or a new independent verification.
