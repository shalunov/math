# Ordered matching (§8.9.1)

[Lean theorem](src/IU891OrderedMatching.lean#L11) · [Named kernel receipt](receipts/IU891OrderedMatching.kernel) · [Literal type and axiom audit](receipts/IU891OrderedMatchingAudit.strict) · [Original scope and dependencies](ORIGINAL-README.md)

Under the original model's internal AD, for any two normalized words, the target reduces to the source if and only if each target random site is matched to a distinct source random site with the required Turing comparison, each target category block is matched to a source category block, and every opposite-type pair keeps its strict order. The proof applies the published §8.8.1 exclusion to the existing assembly on the same model, without an extra hypothesis.

The original checker sealed both new Lean files. The original immutable-source and object ledgers are preserved; the prior dependency objects and replay receipts were not rerun for publication. No compiler objects are included.

[`ARCHIVE-DELIVERY.tsv`](ARCHIVE-DELIVERY.tsv) maps all 19 original files to the public paths. Read comma-free, semicolon-separated `published_paths` in listed order and concatenate their bytes (no added separators). `SHA256SUMS` checks the reconstructed originals; the two source files and individual check receipts are unmodified.
