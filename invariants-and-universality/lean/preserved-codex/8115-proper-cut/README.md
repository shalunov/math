# Proper lower degrees replace inputs in double-jump comparisons

Theorem 8.11.5 in [the monograph](../../../Source/martin-cuts-replacement.tex). The checked printed statement is pinned to public commit `df5b4659fd5ea9f54ec8c2a42ac38804cee5863d`, source blob `fcac4a4c60c75ded8efa146eafd5dc6345106188`; subsequent editorial fixes do not change this theorem.

* [`CohenCut.theorem_8_11_5`, `simultaneous`, and `same_tape`](CohenCut/Theorem.lean): arbitrary internal `IU823FO.Model`, both upper-degree choices (including arithmetic-random final tapes), all competing predecessors and original tapes, the four-degree equality, the additional common value and original-tape conclusion under the join equality, and the final nonreduction without that equality.
* [`CohenCut.many_cuts`](CohenCut/Family.lean): under internal AD, cone-many upper degrees have an internally coded countable array of distinct proper cuts with every pair joining to the upper degree. [`CohenAssembly.hidden_base`](CohenAssembly/Theorem.lean) proves the uniform hidden-base conclusion used to construct the cuts. [Expanded statement](clients/replacement/Statement.lean) checks the actual native hypotheses and all printed conclusions.
* The local theorem is proved in the internal model without an AD hypothesis. Its cone-existence auxiliary uses internal AD (hence also AD+DC as in the book). The native arithmetic-formula implementation uses the model's numbers, computations, fixed finite jump levels and actual fair-null sets; it proves the needed equivalence with the internal small-cover condition under DC. The earlier unnumbered weak-3-random and finite-selection auxiliary is not claimed by this package.

## Incremental verification

There are 49 new modules (24 CohenInternal, 12 CohenAssembly, 13 CohenCut), six checked clients, and three retained sets of original checks. The only direct imports outside this package are `LeastPredecessor.Internal.Bridge` and `RR.ModelOvertCut`; reuse the checked [8.9.3](../893-least-predecessor/README.md) and [A.4.5](../a45-first-jump/README.md) workspaces, including their A.4.3 providers. No old modules are copied here. [Exact prior fingerprints](external-warm.tsv) match the public recorded object identities. Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

With both prior workspaces already checked and their original objects available, run:

```bash
FJROOT=/absolute/path/to/checked/a45-workspace \
PREDROOT=/absolute/path/to/checked/893-workspace \
bash check_new.sh
```

The command checks the exact 45 prior fingerprints before compiling anything. It refuses missing or mismatched warm dependencies; there are no setup, download, or old-module build commands. It compiles only the 49 new modules in the recorded order (reusing an exact existing new object), checks all original object fingerprints, and rechecks all six retained clients against their original outputs. See [source order](SOURCE-ORDER.txt), [client list](CLIENTS.tsv), and [source and receipt checksums](RELEASE.sha256).

The original [selection](receipts/selection/InternalClient.txt), [assembly](receipts/assembly/AssemblyClient.txt), and [replacement](receipts/replacement/CutClient.txt) clients record 177, 86 and 93 axiom checks respectively, all using only propext, Classical.choice and Quot.sound. Their original named incremental kernel replay logs are retained: [selection](receipts/selection/Named.txt), [assembly](receipts/assembly/Named.txt), [replacement](receipts/replacement/Named.txt). Those are original worker receipts, not a new independent replay of the old closure. This release checks the exact archived source and object identities and imports without executing another cold build or replay. The historical archive hashes are provenance only; no private archive is needed for source replay.
