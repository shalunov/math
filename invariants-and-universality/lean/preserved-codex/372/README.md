# Corollary 3.7.2: The largest classifiable observation

The exact [printed statement](https://github.com/shalunov/math/blob/f4cbfc2abf830d26f62d1f469b82d88c4a2a715b/invariants-and-universality/Source/Canonical-Equivalences.tex#L644-L650) asserts both directions for the literal Shani filter relation. The [checked forward theorem](src/IU372Actual.lean#L26) factors every Borel homomorphism to a classifiable relation through the height-`n` prefix, generically. [The reverse](src/IU372Actual.lean#L58) recovers that prefix generically by a Borel homomorphism on the **entire** filter relation, with one allowed default tag. The total observer and the common generic domain are explicit, and at height two the observer is constant.

The earlier proofs of the two directions in [`IULargest`](src/IULargest.lean) and [`IURecovery`](src/IURecovery.lean) are unchanged. The new wrapper supplies the actual single-row ingredient from [§3.6.1](../361/src/IU361ActualSingleRows.lean), rather than assuming it. Both witnesses use the same native filter and truncation from [§3.7.1](../371/src/IUShaniDiagram.lean). A change of relational presentation does not restrict the printed countable-structure targets.

## Source selection and verification

- [Source order](source-order.tsv) selects 194 actual project modules from the verified roots: 172 published §3.6.1 inputs, eight already published §3.7.1 sources, thirteen exact retained §3.7.2 sources, and the new wrapper. It is a derived selection for these repository paths, not the producer's separate workspace profile.
- The joined verification uses only the wide `IUBorelCategoryStock` Git blob `ddf93ec69dbd363f84a9abdc1215a5d30d4bf25a`. Do not co-load the narrower same-name file inspected in the earlier standalone proof. The support sources and public donor files were not altered.
- Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used in the original checks. See the [verification record](verification.md), [dependency pins](receipts/pins.tsv), and [source and receipt hashes](SHA256SUMS). No checks were rerun for publication.
