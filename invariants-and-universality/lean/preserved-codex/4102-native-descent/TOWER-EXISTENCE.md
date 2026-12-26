# Section 4.10.2: internal existence of the diagram tower

[`towerExists`](src/IU4102TowerExists.lean#L84-L87) constructs the literal internal `∃ C E Q, tower w a L C E Q` from internal ZF, the original omega and ordinal, and a supplied actual nominal ladder. It uses the checked first-order functional recursion to construct the entire code, equivalence and quotient row graph on the same membership model. It does not assume a tower or a stage-membership schedule.

This closes the tower-existence component only, not the addressed top-row geometry, the required sharp interval attainment, the AD canonizer or the whole printed §4.10.2.

Follow the [exact existing address/recursion stack](ADDRESS-AND-RECURSION.md). Add `IU4102TowerRows`, `IU4102TowerStep`, `IU4102TowerExists`, `IU4102TowerExistsAudit` in that order, with no new public dependency. [Original source, object and receipt bindings](TOWER-RESULTS.tsv) and [native checksums](SHA256SUMS.tower) record trust-zero strict and separately named kernel exit 0 on all four files. Eleven named declarations use only the standard axioms or none.
