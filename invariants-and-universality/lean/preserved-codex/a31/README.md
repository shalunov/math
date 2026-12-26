# A.3.1: An infinite chain of cofinite graphs

This package verifies the whole [printed Corollary A.3.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/cofinite-minor-ideals.tex#L15-L20). [`CofiniteChain.corollary_A_3_1` and its explicit form](Chain.lean#L54-L72) give an infinite strictly increasing chain modulo the minor-twin relation, with infinite countable cofinite representatives of maximum degree at most three.

The independent proof uses countably many copies of a finite path. For every countable guest, its branch-set minor ideal at stage `n` is given by the finite obstruction list consisting of a triangle, the claw, and the path on `n+2` vertices. Branch sets may be infinite, just as in the printed definition. No connectedness of the host is asserted. The earlier relative-redraw component is separate and is not an input to this proof.

## Verification

The original check used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and no other project proof imports. [The source manifest](SOURCES.sha256) and [original compiler, named kernel and axiom transcript](receipt.txt) are preserved verbatim. The [separate paranoid kernel receipt](replay.txt) records acceptance of the proof export. That export and compiled objects are not included. The original audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

These modules have their own source root. With the pinned Mathlib environment and a clean output directory, preserve the original import order: `Minor`, `Base`, `Composition`, `Forward`, `Chords`, `Components`, `Family`, `Ideal`, `Chain`, then `Audit`. Do not add the isolated root to unrelated module paths.
