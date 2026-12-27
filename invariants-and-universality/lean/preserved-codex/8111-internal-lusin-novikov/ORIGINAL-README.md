# §8.11.1 · Internal Lusin–Novikov enumeration

This extension proves disjoint enumeration by partial Borel graphs in the original internal DC model. It is a scoped result. It does not settle the ZF+DC lower inequality of [Cone content](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1682-L1738). The separate question of a winning strategy on each board remains open here.

## Results

The namespace is IU8111DC.LN. The general endpoint is lusin_novikov at src/LN8111Enumeration.lean line 52. Its only inputs are the arbitrary IU823FO.Model M, internal DC M, a predicate P on Triple M, its Borelness on triple M and the original pointwise AtMostCountable hypotheses. The latter give injections into the model's omega separately for each section. No simultaneous enumeration is assumed.

Enumeration, defined at line 31 of that file, supplies G and D, internal sequences of graphs and domains. Each graph is Borel, is supported on genuine addresses and has singleton or empty sections. The domain test holds exactly when the section is nonempty. Each point of P occurs at exactly one index and every indexed point satisfies P. Distinct indices may have overlapping domains. An empty P section is empty at every index. Every Borel predicate of the pair can be read back along each partial function on its Borel domain.

BorelSeries supplies ExactSeq for the actual sets, and CodeBook supplies two further ExactSeq objects containing their real codes and unique evaluation graphs. The root tests are equivalent on the original chart. The sets of graph entries and domains are restricted to actual chart addresses even when their code representatives could have other members off the chart.

Enumeration.pairs, Enumeration.sections and Enumeration.decoded in src/LN8111Witnesses.lean give literal address, section and decoder statements. The specialization witnesses_lusin_novikov at line 81 uses BorelIncidence and Sections directly. It identifies the graph union with the member and avoidance tests for the original outcome. The domain union is precisely Escape. All definitions preserve the original plays and triple charts.

## Proof

1. LN8111Branches localizes the previous uniform extinction argument to each given internal branch. At a stage with no split, long prefixes of that branch and the selected extensions agree at every tested coordinate. Absence of a slot representing this very branch would keep every prefix alive through extinction. The proof uses the frozen internal induction principle, including for nonstandard model naturals.
2. LN8111Readback uses stage visibility and the exact internal operations to test Long at a word and rule out every smaller word. Least-word uniqueness yields the selected numerical coordinates. The tape of the left sequence gives the actual decoded bits.
3. LN8111Agreement compares these bits with the second coordinate on the triple chart. Intersecting the no-mismatch event with the domain prevents a spurious all-zero output on empty slots. LN8111Graphs applies normalization, Separation and Replacement to collect exact address sets.
4. LN8111Codes uses choose_codes with internal DC for the real codes and the previous unique evaluation machinery for their values. It collects the graph and domain sets themselves separately. collect_slots supplies the family before eliminating repetitions.
5. LN8111Coverage uses the same closed certificate, its injectivity, and the original encode and realOf operations. Every incident point has its own branch, and every recovered branch decodes to an incident point.
6. LN8111First retains the internally least slot separately for each pair. It removes repetitions without discarding other points of the same section. The frozen projection theorem supplies the Borel domains of these single-valued restrictions. LN8111Enumeration uses it again for the pullback of any Borel pair test. LN8111Witnesses proves the literal specialization.

## Immutable inputs and checks

The extension uses stock Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The project Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. The reachable modules use the listed project files and the Lean distribution. The exact project manifests and executable hashes are in inputs/.

The existing V0 archive IU-8.11.1-DC-internal-projection-and-transfer-4a392044.zip has SHA-256 b6ad93fdafb2e986dd14702ca9a185824e12d44b1a6a02fa81bb439e251556f4. Its unmodified source-order.tsv is inputs/frozen-source-order.tsv here. Its 37 DC modules and the 65 [public providers](https://github.com/shalunov/math/tree/4a3920449e2f988044fcf66924b2bfef306c85f7/invariants-and-universality/lean/preserved-codex/) were read from the existing workspace. All 102 sources and compiled objects, both sets of 37 DC logs, and the V0 digest matched before and after validation. No old proof was rerun. The prior sources and objects stay in the pinned packages.

The combined source-order.tsv has 112 entries. Public paths are relative to the repository at 4a3920449e2f988044fcf66924b2bfef306c85f7. V0 paths are relative to that exact archive. LN paths are relative to this package. The 9 production modules use D8111Uniform and its dependencies, reaching 23 DC modules and all 65 public providers. The new audit imports the production endpoint and D8111Audit, reaching the entire 37-module frozen DC package. Only the 10 modules in order.txt were built and separately checked in this run.

Each strict invocation uses trust zero, warnings as errors and both implicit-variable options disabled. Each kernel invocation runs stock leanchecker by module name. receipts.tsv records the exit codes and SHA-256 hashes. Empty production .log files are successful silent runs. The raw module logs and separate .kernel.log receipts are in logs/. validation.log contains the command outcomes. LN8111Audit prints the named heads, the output definitions and 77 explicit axiom reports covering 52 theorems, 14 definitions, the Enumeration structure and its 10 field projections. Both endpoints report only propext, Classical.choice and Quot.sound. See axioms.tsv and logs/LN8111Audit.log.

For independent verification use a fresh working copy of this package and put the matching Lean binaries on PATH. Set DC_BUILD to the absolute directory containing the V0 objects and PUBLIC_BUILD to the absolute directory containing the 65 public objects. Run python3 validate.py in that copy. It checks the toolchain and frozen object hashes before rebuilding and checking the extension. The separate verify_inputs.py and seal.py are provenance scripts for the original workspace layout. SHA256SUMS covers every other package member.
