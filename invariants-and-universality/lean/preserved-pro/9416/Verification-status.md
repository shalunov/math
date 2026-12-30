# Verification status: the fixed-base smooth-fiber counterexample (§9.4.16)

The [printed Lean endpoint](src/Printed.lean) and [numbered-result proof index](../../Recent-coverage.md) identify the formal statement.

The original package reports a clean pinned build and a theorem-specific replay of 36,887 declarations in an empty kernel environment, with only standard Lean axioms in the endpoint. An independent source audit matched the printed statement, the whole Turing-class fibers and its Manthe and Steifer dependencies. **An independent repeat of this package's Lean verification on the preservation runner has not been completed.** An optional replay of all imported declarations timed out; it was separate from the reported successful theorem-specific replay. The original raw compiler and kernel transcripts are not included here; the corresponding checker sources, exact source order, pins and reported verification summary are retained.

For reproduction, follow the [original package notes](README.md), using the pinned Lean and Mathlib versions, [stock imports](mathlib-roots.txt), [build order](build-order.txt), and [proof check sources](checks/). Compile in isolation. The original README and [preserved checksum manifest](PRESERVED-SHA256SUMS) remain unchanged.
