# §3.5.1: Sharp bound for homogeneous restrictions

This package formalizes the complete numbered result `pins:bound` from the [published manuscript](https://github.com/shalunov/math/blob/f2549aad5ede5510f0d96c8c8758406e9701f115/invariants-and-universality/Source/homogeneous.tex#L238-L280).

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The [historical scope crosswalk](Crosswalk.md) explains the direct dependencies and each of the three printed conclusions. It describes the original source workspace: its auxiliary `printed.tex`, environment, warm-object inventory, imports list, pin-check log and independent-product compiler log are not distributed. The exact original printed source is linked above, and the present public source and verification records are linked below. Build the pinned public modules first; compile these local `src/` modules in the order in [the check log index](final/checks.tsv), with their directory and the public objects on `LEAN_PATH`. The original checks used `--trust=0 -j1`; all 18 new modules exited zero. The [endpoint transcript](final/logs/PinsBound351.log) records the standard axioms. [Source pins](pinned.tsv) retain the exact public inputs. No generated objects are included.
