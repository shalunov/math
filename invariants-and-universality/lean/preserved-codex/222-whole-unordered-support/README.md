# Theorem 2.2.2: Unordered support decomposition

The checked statement is [`IU222FO.printed_unordered_support_2_2_2`](grid/src/IU222Printed.lean#L20), over an arbitrary internal model of AD. The underlying [`IU222FO.support_of_ad`](grid/src/IU222Printed.lean#L11) also proves the one-row finite-slice statement used by the proof. The former conditional obstruction is ruled out; it is not a premise of either statement.

[Printed statement](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L256-L268). The conclusion permits arbitrary internally countable index and family sets, including finite and empty ones, and arbitrary internally finite (not uniformly bounded) outputs. The heads and positive block sizes are fixed before the draw. On one full-measure event for the entire family, the blocks are pairwise disjoint, exhaust each output, and contain exactly the degrees whose cone incidences are the specified head. The disjoint-support conclusion does not select an ordering. The singleton consequence checks exactly which rows affect the output under an independent redraw.

## Source and verification

The three directories are consecutive source stages of this proof:
- [Carry](carry/README.md): 77 production modules.
- [Change](change/README.md): 99 production modules, with those exact 77 modules retained.
- [Grid](grid/README.md): 102 production modules, retaining those exact 176 modules.

All 278 production modules are reachable from the printed theorem. The 255 pre-existing modules are pinned by [the original provider table](grid/public.tsv) at commit `67bc5700a9a375e247133d12fcd2e2124d94feed`, with their exact Git identities. The same paths were checked at the release base. These modules are not copied here. The topological source and object-identity order is in each stage's `modules.tsv` (large tables are split into numbered pieces).

The sources and original check records use Lean 4.35.0, pinned Mathlib, trust-zero compilation, and separate [named kernel replay](grid/logs/IU222Printed.kernel). Each production module has both original receipts. The three original named audit logs report only standard Lean axioms or none. This is local verification, not a hosted verdict. No compiler objects are tracked.

Each stage's `ARCHIVE-DELIVERY.tsv` records exact original basenames, sizes, SHA-256, Git blob IDs, and ordered public paths. Concatenate the listed parts in order, and, where the receipt has the corresponding marker, restore `@ORIGINAL_WORKSPACE_ROOT@/` to `/workspace/`, `@ORIGINAL_TMP_ROOT@/` to `/tmp/` and `@ORIGINAL_SHARED_MEMORY_ROOT@/` to `/dev/shm/`. All Lean text is unchanged. This reconstructs all 859 original text members and the three original checksum lists.
