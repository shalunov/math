# Appendix A.2.1: Mixed radix and signed jitter (partial)

Import `A21Jitter` from this directory; it imports `A21Radix`. The general ordinary build remains unchanged. These two files depend on three [immutable Mathlib imports](PUBLIC-MATHLIB.tsv) at `56a005855ea17e0b0958f73ec801ae140b0a1679` and no other local module. In particular, the older Channel and TraceGauge checkpoints contribute no imports to these two files.

[Radix](src/A21Radix.lean) gives the finite clock expansion, exact digit separation and recovery, and a hidden-digit avoidance bound. [Jitter](src/A21Jitter.lean) proves signed close-pair separation and recovery for an even radix, and a finite hit bound with the stated separation hypotheses. They do not establish arbitrary-scale displacement, conjugacy, or the full appendix result.

Both files have their separate original trust-zero compilation and named independent kernel replay records in [receipts](receipts/), using Lean 4.35.0. [The original type and axiom report](receipts/types.log) contains 13 standard-axiom reports. The unfinished development files, binary objects, and interrupted combined replay are not part of this checked partial scope. See the [exact source and import order](SOURCE-ORDER.tsv).
