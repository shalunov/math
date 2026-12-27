# Theorem 6.3.1 · Products

**Checked terminal** `IU631.printed_products_6_3_1 : IU631.ProductsSpec`, in `finish/IU631Products.lean`. Import `IU631Products`. The source Git blob is `d7ddb887e6c12571ed3f8349560efbd3cc613de2`. The consumer `finish/CheckProducts.lean` also checks the expanded proposition without relying on an abbreviation for the outer quantifiers or conjunctions.

[Printed statement](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L205-L233) and [proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L337-L376). The included chapter is Git blob `63ec319ed6295e03f9e68cec7e45691162bf90e3`.

## Interpretation

The terminal is exactly the prior goal from `src/IU631Scope.lean`, blob `98fb4d643d229fa7e3dccb577deddcc867cb4121`. It quantifies over transitive models in IU823.TransitiveZF satisfying IU823.AD. The natural numbers and finite arities in this presentation are standard. The result does not assert model existence or generalize the terminal to arbitrary nonstandard models. Reals are the internal binary reals. Quotient points are actual E₀-class sets. Fullness is witnessed by an internal graph of an injection from the whole set onto exactly the subset. The initiality, cofinality and interval tests use model graphs. The ordered and unordered graphs have exact domains. H is represented using sorted distinct tags with at least three in one interval, and its code retains the unordered set of tags.

For every finite n ≥ 3 at uncountable cofinality and at ω the interval is the entire cardinal. For countable cofinality above ω the theorem uses precisely n = 3 and the specified partition into bounded intervals. On each branch the terminal proves the equivalence with the single C × H(κ) function having full ordinal range on each full tag set. It also proves existence of a witness on unordered inputs from that criterion.

## Proof and source map

* Lines 347–372 use the already checked `IU631FO.products_necessity_6_3_1`, unchanged in `roster/join/IU631Conclusion.lean`, Git blob `375257421e4193fdabd37f707a8683bff2ad7bd3`. Its ordinal readout includes arbitrary positions and repetitions. The earlier mixed proof uses one simultaneous omitted quotient color and actual model-coded thinning. Its ordered comparison comes from ordinary internal AD through IU622Horizontal. It needs no extra §6.1.1 assumption or AD⁺.
* Lines 248–258 and 337–346 use `InternalJ.fixedJ` from §6.3.2. Charts and Fixed identify both the real and quotient objects and verify exact domains, fullness and all three-element ranges. Sections builds the graph taking each subset-coded E₀-class to the corresponding binary-graph class used by §6.3.3. It proves that graph well-defined by eventual equality and verifies fullness both ways. No selector of quotient representatives is introduced into the model.
* Tags33, Partition and Rectangles transport the ordinal tests and encode the given interval family with an internal countable indexing. The proof applies `IU633FO.printed_rectangles_6_3_3` and `IU633FO.any_partition`. The range argument is internal to those rectangle proofs, with the ordinary-AD countability result `IU633FO.chanAD` also checked by the consumer. The separate §6.3.2 tag-range corollary is unnecessary. Both positive graphs use the original `IU631.positiveTransfer`.
* Lines 373–375 require particular care for unordered inputs. Pairs and Anchors use the public `InternalJ.row_swap` to obtain a full constant-tag section and then a bound for each of finitely many two-variable tests. Priorities postcomposes the fixed ternary graph with a real code for an arbitrary natural tag and priority. Each prescribed output is available at every priority on every full quotient subset. For arity n, reserve n−3 distinct anchors in the section. Thin the remaining full set so every triple drawn from the anchors and at most two fresh points has priority below a common bound. This includes repetitions. Choose three fresh points with the prescribed color at the bound. Every triple at least that high must contain all three fresh points and hence has their same unordered color. Top, Bound and AllFinite use that fact to build one symmetric graph with a default on ties of different colors, and its ordered counterpart. This avoids an ordering of Q, a choice of representatives and any dependency on a protected countable-product isomorphism. The independent ω criterion remains in `src/IU631Omega.lean`.

## Exact inputs and checks

The original 156 payload files of the necessity package (archive SHA-256 `cee7db40dc3fad92074477143158ce336b4bb45bfd7c62b6c7b08ff87759c376`) are included unchanged. Its README files, SHA256SUMS and SHA256SUMS.full describe the earlier stages and retain their original status text. This file supersedes those status statements.

`finish/receipts/closure.tsv` is the precise topological dependency list for the terminal, with 213 project modules including 142 public sources, 58 preserved local sources and 13 new modules. The list gives the exact Git blobs, source SHA-256 and object identities, public origins and imports. Objects are omitted. The archive also includes the original auxiliary clients, related public providers materialized during inspection, and their provenance. Use the closure table to distinguish dependencies from auxiliary files. The path column is relative to finish. Lean and Mathlib are external and pinned in the scripts and packages.tsv.

Public §6.3.2 and §6.3.3 sources were selected at shalunov/math `1c0e64a049f92c85189bf3eb685820ef40514e41`. The paths in finish/pins.tsv are relative to invariants-and-universality/lean. Crosswalk comes from preserved-codex/633/check/Crosswalk.lean at that revision, blob `42e4bc78e20b1056d62d739bf002eff6bce9b944`. The upstream folder carries original public source tables, manifests and evidence files with identities recorded in verified.tsv. Upstream manifests describe the original public directories. The final archive manifest covers the selected files and their local paths. Recent-coverage.md checked at `27b75c50b23f008fcf8b1ded20fe73a5fc588121`, Git blob `22d7a708efec764de0224daf5b23568f3bbc1e3e`, lists both producers and no §6.3.1 terminal.

The existing lane objects were reused without re-executing prior proofs. New work used stock Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, trust zero, one thread, both implicit options false, warnings as errors. See finish/receipts for the providers, strict build, fresh import with expanded definitions and 90 axiom checks, named stock kernel replay, and audit. The 90 checks comprise 57 new theorems, 25 new definitions or structures and 8 reused results. Only propext, Classical.choice and Quot.sound occur.

## Verification

In an untouched extraction check the manifests and original logs before any rebuild.

    sha256sum -c SHA256SUMS.final
    sha256sum -c SHA256SUMS.full
    sha256sum -c SHA256SUMS
    (cd finish && python3 audit.py)

To reproduce in a separate clean extraction, set ROOT to its absolute path and start in the matching built Mathlib checkout. These commands regenerate objects and logs.

    lake env bash "$ROOT/verify.sh"
    lake env bash "$ROOT/verify-rows.sh"
    lake env bash "$ROOT/roster/verify.sh"
    lake env bash "$ROOT/roster/join/verify.sh"
    lake env bash "$ROOT/finish/verify.sh" providers

The archived receipts record the original run. The source and object hashes can be compared independently of log formatting. No publication was performed.
