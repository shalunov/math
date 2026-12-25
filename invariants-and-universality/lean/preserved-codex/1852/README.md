# §18.5.2: Coanalytic ideals

The Lean endpoint [`printed_1852_coanalytic_ideals`](src/IU1852PrintedCoanalyticIdeals.lean) is the original coanalytic-ideal corollary. It uses the countable-separation representation from §18.5.1 and proves that the same minimum covering number is 1, countably infinite, or the least eventual-domination cardinal, with the last case exactly for the non-Borel ideal. The improper case is included.

Printed source: [`end:dominating`, lines 641–676](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/return.tex#L641-L676).

The [source order](order.txt) lists the new modules. The [prior-source pins](provenance/accepted-1851.tsv) refer to the 13 exact proof modules reused from [§18.5.1](../1851/README.md). Their paths resolve under the sibling `1851/` directory; the archived prior JSON records named in the TSV were not part of that public source release. The [direct imports](provenance/direct-imports.tsv) and [toolchain pins](provenance/pins.tsv) are retained.

The [build table](receipts/build.tsv) binds the exact 10 proof modules and one audit to 11 successful producer Lean 4.35.0 exits. The [terminal log](receipts/10.log) uses only `propext`, `Classical.choice`, and `Quot.sound`. The [audit](receipts/11.log) covers 59 declarations, and [module 1](receipts/01.log) records two nonblocking style lints. No separate leanchecker run or explicit trust-zero flag is recorded in these receipts.
