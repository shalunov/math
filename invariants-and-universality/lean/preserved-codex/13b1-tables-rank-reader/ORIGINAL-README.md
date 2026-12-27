# §13.B.1 · Local forcing, rank and game proofs

**Partial result. No numbered credit.** The target is [Theorem geo:t:positiveborel, lines 3403–3405](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3403-L3405). The relative consistency implication is still open. Its hypothesis is consistency of ZFC with a Woodin cardinal and a larger measurable. A single resulting ZFC model must satisfy both universal tests, one for Cantor space and one for the usual line. For arbitrary sets of pairs in that model, Borel vertical sections and Borel traces on every continuous graph must imply Borelness. The two Khezeli consequences must hold in that same model. No implication from syntactic consistency to a transitive set model is used here.

## What the new Lean source proves

Import `IU13BProduction`. The [crosswalk](CROSSWALK.md) maps the source to the original proof, describes the hypotheses precisely and lists the remaining gates.

* `IU13B.Tables.construct` constructs the internal first forcing, then the carrier and order of the triple forcing using finite clopen tables and the indicated ground hypotheses. It preserves the actual public names, order, generic filters and atomic forcing semantics.
* `IU13B.Prefix.Diagram.reading` proves that a fixed countable well-ordered diagram admits a Borel test and name reader with an exact semantic chain criterion on the same tuple.
* `IU13B.Rank.both` excludes both reductions for a continuous function when its ω₁-table is in the given ground with a generic. `Rank.cantor_failure`, `line_failure` and `khezeli_failure` give necessary obstructions using the public two-game result.
* `IU13B.Projective.both_games` verifies the precise Δ¹₂ complexity of the two payoffs from Δ¹₂ definitions of the tested set. The iteration and determinacy proofs needed to produce those definitions and strategies remain open.

## Reproduction

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with its recorded Lake manifest. Start in a fresh extraction with only these stock packages in the Lean paths. Paths must be absolute. The archive includes all nonstock Lean sources. The default verification script needs no network. Run

```sh
sha256sum -c MANIFEST.sha256
bash verify.sh
```

[closure.tsv](closure.tsv) gives the complete nonstock dependency order, module names, direct imports, byte counts, SHA-256 values, Git blob IDs and immutable public owners. A dash indicates a new unpublished source. The Git object digest is still computed locally for those rows. The 78 source modules in order comprise 13 public ground providers, 18 earlier modules from this same lane, 34 public game providers including the Wadge receiver, and 13 new modules. Entries in `stock-roots` delimit stock dependencies. The original Wadge provider list is in `src-list.tsv`. The complete verified paths and Git identities are in `closure.tsv`. The public coverage pin is [1c0e64a](https://github.com/shalunov/math/blob/1c0e64a049f92c85189bf3eb685820ef40514e41/invariants-and-universality/lean/Recent-coverage.md), blob `363e4a1223c9c3e66b9ac73fda0996d377dfc2fb`. It lists scoped work at §13.B.1.

The original source, manifest, verification files and receipts are preserved under `prior/`. The current run reused those checked objects without recompiling prior proofs. It compiled the public Wadge providers once in the recorded order. For the final run `VERIFIED_PROVIDERS` contained just these providers and the earlier checked objects. The output directory for the 13 new modules was empty. Leave that variable unset for a full offline build from the included sources.

[Strict compiler log](logs/strict.log) records trust zero, one compiler job, disabled automatic and relaxed automatic implicit arguments, and warnings as errors. [Named replay](logs/named.log) checks each new module with `leanchecker -v`. [Axiom output](logs/axioms.log) lists all 109 named theorem roots and seven endpoint types. [Audit](logs/audit.log) compares the names and the axiom allowlist. [Kernel replay](logs/kernel.log) checks their joint dependency closure from an empty kernel environment and compares the resulting types. The verification tools are outside the proof imports. No compiled objects are distributed.
