# §8.11.1 Cone content — checked scope

This is a partial result for the numbered theorem. Its ZF+AD assertion holds for every internal family. Under ZF+DC the upper inequality and the construction of the Borel witness relation with countable sections are proved. The reverse inequality for the DC clause remains open here. Do not mark the whole theorem as checked.

## Sources and status

- [Manuscript, setup through proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1680-L1744). The theorem is inv:t:content at lines 1692–1699. The Git blob is 2cc034353cd9a50c6549fd7924becdadce71f143.
- [Canonical coverage at final inspection](https://github.com/shalunov/math/blob/dc79e1b5d9e7228692aefc5d150e794ecada3e75/invariants-and-universality/lean/Recent-coverage.md), blob b4848ffd58705786639020b49b624a156b89b269. This inspection found §8.11.2 and the ordinary §8.11.4 entry. It found no §8.11.1 row. No change to coverage or other public files is included.
- The immutable public import and project pin is shalunov/math 1c0e64a049f92c85189bf3eb685820ef40514e41. The exact paths, Git blobs and SHA-256 hashes of the dependencies are in source-order.tsv. The two direct project imports are J821Optimal and IU823Interpret. The closure includes CohenModel and the needed modules from the public 8.2.3 and 8.2.1 packages. It does not import the ordinary degree result or the ordinary effective-oracle proof.

## Interpretation and proved assertions

The printed quantity δ is the infimum, over degrees c, of the fair-coin outer measure of the union of all A_d above c. The second infimum s_b uses b-c.e. open covers having b-computable measure. The theorem asserts equality s_b(A_b) = δ on a cone for every family under ZF+AD, and the same equality under ZF+DC for Borel incidence with countable sections.

IU8111.checked_scope_8_11_1 in IU8111Scope is the joint scoped endpoint. The separate main AD result is IU8111.cone_content_internal_ad in IU8111Internal. Its witnesses are a single real in the given model for the common strict upper cut and a real in that same model for the cone base. All b above it have the same cut at every internal dyadic precision. IU8111.law_formula supplies a pure membership formula for the law with the family as a free variable. The ambient Lean theory does not assert AD. The parameter IU823FO.Model has the membership axioms and full first-order separation and replacement schemes, including for models with nonstandard natural numbers. AD quantifies over internal payoff sets with internal winning strategies. DC uses internal serial relations and internal sequences from a given starting point.

An arbitrary set F of pairs of whole degrees and reals encodes the incidence of A. The restriction to such pairs is all that matters. In IU8111Families, incidence_set takes an internal graph G to an internal incidence set F by separation, using the internal degree quotient. incidence_value proves the fiber agrees with each unique graph value. cone_content_graph_ad applies the same law to those fibers. This construction works for arbitrary internal subsets as values, without any representative selector. No subsequent result of §8.11 is claimed.

The representation uses open covers and fair-coin counts of distinct level-n cylinders, divided by 2^n. Cap means a bound at every depth. Less expresses strict comparison by a finer dyadic grid. Delta uses arbitrary internal open covers above a base. Content uses an internal oracle program for an increasing clopen exhaustion and a separate program for dyadic mass brackets, with no uniformity between oracles. The finite-cover argument in IU8111Compact proves cap_mono for actual inclusion of opens. IU8111Names gives admissible_program, ce_enumerates and enumerates_ce. IU8111Mass proves mass_iff, including unattained dyadic endpoints, and content_iff. The proof works in this direct measure representation. It makes no comparison to an ambient real-valued Mathlib measure of a nonstandard space.

IU8111Upper codes the relevant bases, open names and mass names together. IU8111Board gives the ban player the first move, so this player is II in print and first in the Lean natural-move game. The initial budget is a/2^k. The nth subsequent budget is 2^(-k-2n), for n at least one. In IU8111Cost, only 2^n opponent bit prefixes are needed for that round. The combined additional cost is at most 2^(-k). A blocking strategy thus gives the requisite cone cover at the raised budget. The other direction uses the computable stage schedule, consecutive stage differences and the transmitted oracle bits in IU8111Exhaustion and IU8111Play. IU8111Equality collects strategies in one oracle and refines the grid once to absorb the extra unit. This cut argument includes δ = 0.

## First unproved step for ZF+DC

IU8111.cone_content_internal_dc_upper proves s_b(A_b) ≤ δ on a cone for all internal families. The actual payoff set exists in the same model by board_exists. IU8111Projection, IU8111Borel and IU8111Graph prove continuity of the outcome, openness of being trapped, closed legality, and that Witnesses is Borel with internally countable sections for the stated incidence hypothesis. Chart.Borel tests internal sigma algebras with internal countable unions. The section injections are objects of the model.

The first missing step along the printed route is to prove in this model under DC that Escape, the existential real projection of Witnesses, is Borel on plays. This requires the countable-section projection argument of Lusin–Novikov on these internal spaces. board_borel transfers that projection conclusion to WinSet. Next, obtain an internal winning strategy for either player for each such Borel board. The printed route via L[p] requires the corresponding internal code, strategy and emptiness absoluteness for the counterplay set. Neither projection nor Borel determinacy is postulated by the endpoint. Given a winning strategy, board_decided and cone_content_dc_of_decided identify exactly how the already checked lower-bound argument applies. An external theorem giving a strategy for standard plays would leave the internal gate unresolved.

## Verification and reuse

Lean 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The project pins Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The actual imports use the Lean distribution and the listed project modules only. The local Lean and leanchecker executable hashes were matched against original/preserved-codex/821/toolchain.txt.

- The closure is 49 pinned modules and 19 new modules including two audit files. Sources, compiled objects and strict logs for all 49 providers match the original public 821/receipt.tsv hashes. The original provider manifests and receipts in original/ retain their original scope, which can include unrelated rows. originals.tsv identifies each by immutable path and blob. Only the exact reachable source and object closure is placed in src/ and build/.
- Each new module passed strict elaboration at trust zero with warnings as errors, automatic and relaxed automatic implicits disabled. Each also passed a separate named leanchecker replay. The check and verify scripts record the invocations. The source-order.tsv status fields summarize the successful runs. Blank kernel cells refer to reused providers. An empty strict log means the command emitted no diagnostics or output.
- The two audit logs contain the checked signatures and individual transitive axiom results. The 221 explicitly named declarations use only propext, Classical.choice and Quot.sound or subsets thereof. axioms.tsv tabulates these results. The named kernel receipts are logs/*.kernel.log.
- SHA256SUMS covers every other file. To reuse the objects with that toolchain, set LEAN_PATH to the absolute build directory. Import IU8111Families for the graph and joint results or IU8111Internal for the AD cut and DC upper bound. The audit modules are separate.

For independent verification in a clean directory, preserve the supplied receipts and run the following with that Lean distribution on PATH. The commands below compile in a separate directory.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
workdir=$(mktemp -d)
cp -r src check verify order.txt new-order.txt "$workdir/"
cd "$workdir"
mkdir build logs
export LEAN_PATH="$PWD/build"
while read -r m; do bash check "$m"; done < order.txt
while read -r m; do bash verify "$m"; done < new-order.txt
```

