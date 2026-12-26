# Section 4.10.2: addressed rows, finite paths and internal functional recursion

[`rowValuesExists`](src/IU4102AddressRow.lean#L24-L26) constructs the actual set of selected predecessor values from the given row roster and internal set of selected indices; the row comparison forgets repeats, including empty selections. [`addressedValuePairExact`](src/IU4102AddressRow.lean#L99) checks the concrete parent tags.

[`addressedPathValue`](src/IU4102AddressPath.lean#L94-L102) constructs all finite prefixes of the supplied actual internal path, its diagonal at a modeled limit, and its internal dependent value graph. It uses the original tower, ladder, and genuine supplied `AddressNodeBank` with the exact internal natural-index domain.

[`internalFunctionalRecursion`](src/IU4102FunctionalRecursion.lean#L195-L197) establishes unbounded first-order functional recursion on a supplied internal ordinal for an actual formula step with same-model functionality and totality on histories; uniqueness is checked separately. This is not the older bounded stage-membership optimizer. These modules do not produce the global addressed schedule or geometry, interval attainment, the AD canonizer, or the whole theorem.

Start from the [already checked conditional-bounds stack](CONDITIONAL-BOUNDS.md) and add the exact updated [35-source public pins](PATH-PUBLIC-PINS.tsv). The new direct public edge `IU4103Histories` is Git `84e75a4de32ad38c9a22b4a4763c93e1f5947dfe`. Use the existing strict trust-zero/Werror commands and local order `IU4102AddressRow`, `IU4102AddressPath`, `IU4102FunctionalRecursion`, `IU4102AddressAudit`.

[Original source/object and result bindings](ADDRESS-RESULTS.tsv), [checked source and log hashes](SHA256SUMS.address): strict compiler and separate named stock `leanchecker` exit 0 for all four modules. Eleven named audit reports use only the standard trio or none. Compiled objects are not published.
