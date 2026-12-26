# Fixed-cardinal contrast in a shared Cohen model (§16.4.10)

[Printed statement and proof](../../../Source/Boundary-of-Universality.tex#L3779-L3784) · [Checked conditional endpoint](src/FixedResult16410.lean#L27) · [Original build and replay record](receipts/phase4.log)

This exact source constructs the elementary countable GCH ground once a GCH model is provided; in the given exact generated pair it proves the Cohen cardinal, ordinal and cofinality preservation and continuum equation. It also supplies the ambient metrizable SIN fixed-host results and the shared ordinary-name reader on that pair.

The printed relative consistency is not established here. The conditional endpoint assumes: relative GCH consistency; model-internal `ExtensionRealization` with valuation and subset reads on the exact ground and generic; `MetricInputs` for the internal GCH model; and internal `CentralOmission`. Its separate spectrum adapter retains the actual `TraceRealization` premise. In particular no countable trace is identified with all ambient subsets. No numbered credit.

The exact [upstream source manifest](upstream.tsv) binds 109 unchanged public modules. The original strict and separately named kernel output binds all 45 new source/object pairs; the two separate fresh kernel results and 251 declared standard-axiom outcomes are preserved. The 121,684-byte source archive passed all 62 member checksums (SHA-256 `a5a463b0cceb8b3b8f6e605b26dc1059448a73be364f9a69534809b72605d287`). Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Proof source is unchanged. [Original receipt digests](receipt-original-digests.tsv) identify the transcripts with normalized build paths.
