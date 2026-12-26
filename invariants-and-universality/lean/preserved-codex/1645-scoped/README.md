# §16.4.5: checked decoder spectrum and conditional jump

The [printed jump theorem](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex) is not counted here as a complete formalization.

* [`IU1645.decoderSpectrum`](src/JumpAPI1645.lean#L34) proves the actual decoder spectrum in the native Boolean-name semantics at the printed ground hypotheses: one extension, both intervals, finite arities, and simultaneous tables for countable families.
* [`IU1645.jump_of_algebra`](src/Jump1645.lean#L13) proves the jump from [`IU1645.AlgebraProducer κ`](src/AlgebraAPI1645.lean). The missing input supplies the four actual Boolean algebra constructions and the associated tensor/group upper hosts and lower tests. This is not an independent generic-model transfer.

[Original source and object order](source-order.tsv) records all 89 modules (58 immutable sources, 31 new modules); [repository source selection](public-replay-order.tsv) resolves the same module names and bytes without re-adding the public transfer or other donors. The original [hash recheck](receipts/recheck-hashes.tsv), [strict endpoint](receipts/compile/Jump1645.log), [named kernel check](receipts/kernel/Jump1645.kernel.log), and [566-declaration audit](receipts/Audit1645.log) are preserved. Original SHA-256 `60d0937a40ff8717afa155d160b1a2ca4853910871145ce8f1a9db2ab7cbaa80`; Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No check was rerun for publication.
