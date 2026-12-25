# §15.10.2, exact theorem replay evidence

The strict run used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.

All 76 new modules [compiled successfully](verification/passed.tsv). The [kernel replay index](verification/replay-index.tsv) matches 16 logical declarations from the preliminary pass and 802 from the successful resumed pass. Only three Lean-generated unsafe implementation helpers are outside the logical replay count; the ordinary logical definitions they implement were replayed. All 6 terminal axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The 444 recorded axiom queries contain 441 reports with that trio and three axiom-free declarations.

The complete returned archive has SHA-256 `600ef6511e89de009584eebf5f6e4da415c90a494d7ea3139c8196d787d8b3c2`. Publication authenticated 1,779 archive member digests, the 76 source/object/log identities, all six terminal heads, and all 257 existing dependency blobs. It did not rerun Lean.
