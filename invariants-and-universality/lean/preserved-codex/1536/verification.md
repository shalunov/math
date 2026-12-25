# Recorded verification for §15.3.6

The producer used Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [recorded toolchain and source pins](pins/pin-review.txt) and [book provenance](pins/verified.txt) are preserved. The published source bodies are byte-identical to the checked originals.

- [modules.tsv](modules.tsv) binds each of the 42 source bytes and object hash records to the exact [compiler and kernel log files](receipts/). All 42 compiler exits are zero with warnings as errors and implicit parameters disabled. All 42 final named kernel exits are zero.
- The [terminal log](receipts/PID.Variant.log) gives the actual elaborated statements and standard axiom set for `uni_variant`, `variant_minima`, and `residue_iff`.
- The [axiom audit source](audit/CheckAxioms.lean) and [all 953 exact declaration reports](audit/axiom-reports.txt) are preserved. They permit only `propext`, `Classical.choice`, and `Quot.sound`. The published audit report retains the original declaration, count and exit lines from the full audit log, without workspace paths.

The exact producer text edition had SHA-256 `dc8a12bd4ead0d2a74b2254e0a308f05d62719a36f9f6c312c9749138ef31fec`, 467,842 bytes. Its 115 member identities were independently inspected, not executed. This release provides normal Lean source and selected original evidence; it does not include the workspace archive, producer scripts or binaries, and no compiler or kernel replay was rerun for publication.
