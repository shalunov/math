# Images of Martin measure, §8.11.3 (partial)

The checked scope is **(1) iff (2)** on all internal subsets, with a separate fixed-oracle consequence. Do not index this packet as a proof of all four clauses.

## Source and meaning

* [Printed corollary and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1794-L1811), label `inv:c:content`, Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. Lines 45–61 define the laws. Lines 1682–1792 give the two results invoked for the remaining implications.
* [Coverage checked](https://github.com/shalunov/math/blob/27b75c50b23f008fcf8b1ded20fe73a5fc588121/invariants-and-universality/lean/Recent-coverage.md) at blob `22d7a708efec764de0224daf5b23568f3bbc1e3e`. The public dependency revision in `pin/revision` precedes that refresh by four commits. No project provider in the closure changed in that comparison.
* The entry point `IU8113.images_of_martin_1_2` in `src/IU8113Images.lean` uses arbitrary `IU823FO.Model` and raw internal AD. `internal_laws` and `push_iff_images` use the equivalent internal numerical-game statement. No model existence, standard omega, external determinacy, lift of F, or pointclass restriction is assumed. The domains, functions, subsets, images and the three sets of large events are objects of one model. The proof does not separately assert a general zero-one theorem for the fair law.
* `fair_iff` identifies the direct Cantor cylinder test with the singleton product of `IU222FO`. For each internal k the exception is covered by an internal sequence of cylinders. Fixing n distinct bit sites costs 2^(-n). Internal pairwise incompatible payment strings of those lengths under a common k-zero prefix certify total cost at most 2^(-k). `prefix_eq` and `coin_prefix` identify the law with the printed one for each computable prefix.
* `image_spec`, `image_real` and `union_iff` verify the internal cone image and its union. Its inverse image contains the original cone. In the converse direction an internal preimage failing to contain a cone misses some cone by AD. That cone's image cannot be conull while disjoint from a fair-large event. `eq_iff_push` translates the all-subset test into literal equality of the internal sets of large events.
* `images_iff_hits`, `push_iff_bank` and `push_iff_oracle` supply equivalent positive-target tests for fixed sets, internal sequences of sets and arbitrary internal assignments to real codes below a fixed oracle. `joined_bases` and `hits_to_bank` use a single internal sequence supplied by determinacy, including every nonstandard index. `fixed_oracle_closed` applies the tests to closed sets coded by the complement of a stage-indexed enumeration of cylinders.

## Open gate

For each fixed a the proof obtains a base b above which every positive closed target enumerated relative to a is met. Clause (3) requires one base working at every x above it for the targets enumerated relative to **that x** with x-computable measure. Taking a equal to x after choosing the base reverses a quantifier. The same-model cone-content step at value one for the degree family is still required, including the moving admissible covers and the internal measure argument for the converse. Nor is (4) proved. The public §8.11.2 proof at `lean/preserved-codex/8112/src/IU8112ContentOfDegree.lean` uses ordinary tapes. It supplies no internal relative Schnorr theorem for the model's own naturals and reals. No hypothesis in the new endpoint substitutes either result.

## Verification and transport

The complete new source is in `src`. The 65 unchanged public sources in `providers` are identified by repository path, Git blob and SHA-256 in `pin/public.tsv`. The two direct project imports are IU222InternalLaw and IU882ConeLaw. The only stock imports are Init and Lean. The repository Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. No Mathlib module was needed for this closure. The Linux Lean 4.35.0 release used commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The compiler distribution and compiled objects are omitted.

The original project manifests are identified by `pin/upstream.tsv`. Some list other modules beyond the exact closure. `receipts/objects.tsv` gives the original project source and object digests. The original provider build transcripts are in `receipts/public`. Only the inherited IU823Scope build disables its unusedVariables linter. No such exception applies to the new sources. `receipts/strict.log` records trust zero with warning errors and both automatic implicit options off. The separate `kernel.log` replays 53 new constants against their imports via stock Lean.Kernel.Environment.replay. All 52 named roots match the replayed ConstantInfo. `axioms.log` records independent imported type ascriptions and axiom reports for all 52. Only propext, Classical.choice and Quot.sound occur.

For an independent reproduction in a clean extracted directory, put the pinned Lean on PATH or place the official lean-4.35.0-linux directory alongside env.sh. The commands below preserve the included receipts.

```bash
sha256sum --check SHA256SUMS
mkdir obj data
source env.sh
python3 build.py IU222InternalLaw IU882ConeLaw
python3 verify.py new-receipts
```

For a source-only handoff retain the complete new module and audit sources, both verification scripts, env.sh, pins and original receipts. The provider contents may be resolved from the exact pinned public paths. No private provider is required.
