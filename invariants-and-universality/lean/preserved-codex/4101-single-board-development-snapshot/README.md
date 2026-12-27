# §4.10.1: Single-board development snapshot

**Development only. This snapshot was not independently replayed at release and is not a proof of the numbered theorem.**

This snapshot preserves 44 exact recovered chart-development modules, plus their 51 exact reachable single-board predecessor modules. The chart sources preserve the original raw carrier and guard schedule, and extend the chart-inspection and successor/limit comparison development. The first missing proof step is successor reflection; the full limit evaluation, all-cut range property, same-parameter relative code, interval geometry, and arbitrary-family canonization remain open.

The original terminal run reported strict compilation of all 44 newer modules and separate independent checks through [`IU4101ChartInheritance`](next/src/IU4101ChartInheritance.lean), the first 40. Its raw receipts could not be recovered; no replacement proof or axiom check was run for this release. The four subsequent modules ending at [`IU4101ChartScreen`](next/src/IU4101ChartScreen.lean) had strict trials only and no independent check. The archived predecessor checkpoint had its own original checks; their status is not transferred to the newer development. No new successful replay is asserted.

## Imports

Use Lean 4.35.0 and the monograph’s pinned Mathlib, Batteries and ImportGraph. [SOURCE-ORDER.tsv](SOURCE-ORDER.tsv) lists all 95 exact local sources in dependency order, with each source’s SHA-256 and direct imports. The [public-provider manifest](UPSTREAM-PINS.tsv.part-001) continues through part 004 and gives 848 already public source identities at immutable revisions. They were matched against their exact public Git trees. The tracked `prior/src` and `next/src` modules have unique basenames; use both in the source path for an isolated compilation from the manifest. A downstream checker may choose the first-40 cutoff before validating the trial-only continuation.

Only the original Lean sources and public source manifests are included here. No binary objects, private filesystem paths, pending axiom-query client, failed records, or invented receipts are supplied.
