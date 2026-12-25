# §18.5.1: Countable separation

The Lean endpoint is [`printed_1851_countable_separation`](src/IU1851PrintedCountableSeparation.lean), including the improper-pair case. It treats the Fréchet ideal on countably infinite `N`, the actual Cantor representation and discrete partition, and equality of the two minimum nonempty cover numbers. Analyticity is used only for the final three equivalent finiteness conditions.

Printed source: [`end:separation`, lines 544–562](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/return.tex#L544-L562), with definitions at lines 513–542.

The exact ordinary sources are in [compilation order](order.txt); [direct imports](provenance/direct-imports.tsv) and [toolchain/package pins](provenance/pins.tsv) are retained. The producer recorded successful Lean 4.35.0 exits for the 13 proof modules and the final audit, bound to the file hashes in [build.tsv](receipts/build.tsv). The [terminal receipt](receipts/13.log) uses only `propext`, `Classical.choice` and `Quot.sound`; the [audit](receipts/14.log) records 85 declarations. [Module 7](receipts/07.log) emitted one `linter.unnecessarySimpa` warning. There is no separate leanchecker run recorded in this packet.
