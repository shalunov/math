# Section 4.10.2: internal limit values and prefix readout

[`rankReaderFamily`](src/IU4102RankReaders.lean#L93) uses actual internal Replacement to collect the reader graphs over every rank in the supplied tower, with a literal binary real at rank zero rather than a singleton quotient.

[`limitQuotientValues`](src/IU4102LimitValues.lean#L203) identifies any internal nonzero limit row with exactly the attainable dependent value graphs along its actual supplied ladder. Equality of those graphs is equivalent to the tower relation; the internal bijection does not select representatives. This includes both the identity and increasing-cofinal ladder cases.

[`prefixReadout`](src/IU4102PrefixReadout.lean#L137) builds raw and quotient relation tables, all cuts and top separation from supplied actual internal rank labels and a `LabelQuotient`. [`prefixPresentation`](src/IU4102PrefixReadout.lean#L183) obtains the nominal presentation and algebraic `PrefixBase` using the supplied Borel basis and quotient identification. Neither result constructs the required addressed evaluator/identification, interval forward/attainment, or the internal AD canonizer. This is not the whole printed theorem.

Keep the [native public pins](PUBLIC-PINS.tsv), [scope of the previously published height/successor sources](RANK-VALUE-ADDENDA.md) and same stock build commands unchanged. Local order is `IU4102RankReaders`, `IU4102LimitValues`, `IU4102LimitValuesAudit`, `IU4102PrefixReadout`, `IU4102PrefixReadoutAudit`. The extra direct edge `IU4103Caps` goes to its already-pinned exact public source. The [limit](LIMIT-RESULTS.tsv) and [prefix](PREFIX-RESULTS.tsv) source/object/receipt bindings give original strict compiler and separate named kernel exits of 0 on all five modules. The two original audits report twelve and six declarations with standard axioms or none.

[Original limit checksums](SHA256SUMS.limit) and [original prefix checksums](SHA256SUMS.prefix) preserve every checked source and ordinary receipt without publishing compiled objects.
