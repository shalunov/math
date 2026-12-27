# §8.11.4 · Borel tests for relative randomness

[InvariantChoice.tex, lines 1836–1904](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1836-L1904) has Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. The label is `inv:t:yu`.

[YuEquivalence8114.lean, line 21](src/YuEquivalence8114.lean#L21) proves `IU8114.Transport.inv_t_yu`. For every `M : IU823FO.Model.{u}` and `dc : IU8111.DC M` its conclusion is

`(BTest M ↔ Yu M) ∧ (Yu M ↔ Uniform M) ∧ (BTest M ↔ Uniform M)`.

The proof establishes equivalence. The consistency question following the proof at lines 1903–1904 remains separate.

## Printed statement

| Lines | Formalization |
| --- | --- |
| 1836–1839 | `IU823Sem.lean` defines the ZF model with separation and replacement for formulas. `IU8111DC.lean` defines dependent choice for sets and relations in that model. The theorem has no further hypothesis. |
| 1840–1846, B | `IU8114.Transport.BTest` in `YuPrinciples.lean` requires a Borel `RealMap` and `Program.Invariant`. For each coded invariant Borel set A of reals, `ConeLaw` equates membership of f(x) in A on a cone with `Full M A`, meaning the complement is `FairNull`. The covers have internal dyadic bounds 2⁻⁽ⁿ⁺¹⁾. |
| 1847–1848, Y | `Yu` requires an invariant Borel map g with `MartinLof x (g x)` at every real x of M. This quantifies over M's oracle computations and enumerated tests with the original fair budget. |
| 1849–1853, U | `YuChartsU.lean` defines `Uniform` for every `Presentation M`. An arbitrary internal carrier X has an injective naming graph with coded Borel image. `CBER` requires a coded Borel equivalence relation on X with countable sections. `PositiveField` requires a coded Borel field P on X × Cantor space with all sections positive. `Selects` gives a Borel map, an internal graph on X, pointwise membership in P and equality of output degrees on E. The sections may vary along an E-class. `YuGraphForms.lean` proves `uniform_iff_graph` for the direct total single-valued Borel graph formulation. |

## Printed proof

* Lines 1857–1859 use `YuInner.lean`, specifically `Y_implies_B` and `random_cone_law`. Fixed null covers and the common upper bound rule out a cone in the null case. The invariant positive case uses inner approximation and the closed test.
* Lines 1861–1873 are completed by `B_implies_Y` at lines 13–18 of the new source. `fixed_instance` forms the actual family F of output degrees and a board W. It proves Borel incidence, countable sections, the coded payoff, the unit cut by positive closed saturation, and exclusion of blocking at the fixed parameters. The public `IU8111.decide_borel_sections` applied to this F and these two section proofs yields `Decided M F (S 1) (ev 1)`. This assertion depends on F and the parameters. W witnesses the board encoding. `fixed_client` takes the very same family equation and decision. It resolves the missed conull set and undecided cases of the native obstruction. In the successful case `Program.relative_layer` uses the first universal layer of mass at most 1/2, enumerable in x and admissible at the jump of x joined with c. The least passing program relative to f((x ⊕ c)′) supplies the Borel degree-invariant x-random output.
* Lines 1875–1876 use `U_implies_Y` in `YuSpecialize.lean` by specializing to Turing equivalence and the positive sections of relative randomness.
* Lines 1876–1900 use `Y_implies_U` from `YuUniform.lean`. `positive_trees` derives the Borel field of positive closed subsets. `Presentation.CBER.orbit` obtains involutions and a word array with an identity row and computable reindexing in both directions. `Exit.first_tail` applies recurrence relative to that array. The first successful tail map is Borel and preserves degree.

All unqualified transport names here belong to `IU8114.Transport`. The expanded types and proof terms appear in [the audit receipt](raw/AuditYuEquivalence8114.strict).

## Source and custody

[Source order](source-order.tsv) lists 490 project modules including the audit in dependency order. The revision column distinguishes public shalunov/math revisions, entries from the existing Yu archive by SHA-256, and the two new files. The 488 earlier providers consist of 457 public sources and 31 existing Yu sources.

* The public [transfer provider](https://github.com/shalunov/math/blob/bb216c1b4a63260d65a8b60a0973bf8cefb3ffa4/invariants-and-universality/lean/preserved-codex/8111-whole-cone-content/src/I8111Transfer.lean#L13) has Git blob `86129f45fedaa2c9223d563399c71ad69ee42406`. [Public pins](raw/public-pins.tsv) bind the original transfer receipts, including named kernel log `fb5cb6797f11e33b6bdc7489e457be03fe0cbea5`, and all three parts of the original source order. Their concatenation has 136630 bytes and SHA-256 `a994b823181243346714c9986768ecc6b4d56b2e6d4356d6b7f86aa522be2679`.
* The original Yu archive is `Yu-8114-DC-Borel-transport.zip`, SHA-256 `4813f72180d180ce8ecd16de5124a11dc17413b5c5dd186b60e7ae4dbb302b57`. The production rows are `YuChart` through `YuExactClient` in its original `modules.tsv`. The prior audit is outside the production closure. No additional archive or upload was created.
* `I8111Transfer` needs 420 project modules inclusive. All 88 overlapping entries of the two manifests agree in source Git object, source SHA-256, imports, object size and object SHA-256. Only the 332 missing modules were compiled for ingress. Every resulting object matched the published digest. The existing Yu modules and all their providers were reused unchanged. No separate kernel replay of an older proof was run.

## New checks

Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib checkout `56a005855ea17e0b0958f73ec801ae140b0a1679`. This proof imports no Mathlib modules.

[Receipts](receipts.tsv) records source and object identities and each exit code and log digest. Both new modules passed strict trust-zero compilation with both implicit-variable options disabled and warnings treated as errors. Each was separately checked by name with stock `leanchecker -v`. The logs include exact commands.

| Module | Source | Strict | Kernel |
| --- | --- | --- | --- |
| Production | [YuEquivalence8114](src/YuEquivalence8114.lean) | [strict](raw/YuEquivalence8114.strict) | [kernel](raw/YuEquivalence8114.kernel) |
| Audit | [AuditYuEquivalence8114](src/AuditYuEquivalence8114.lean) | [expanded audit](raw/AuditYuEquivalence8114.strict) | [kernel](raw/AuditYuEquivalence8114.kernel) |

The audit checks the actual direct imports, obtains the axioms of both new declarations and traces project constants in their types and bodies. The trace reaches 4500 names and contains no AD dependency. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. The initial audit expected the entire universal test construction. The final audit checks the first-layer construction actually used by the proof, including `Oracle.half`, `universal_first`, `one_jump` and `Program.relative_layer`. The production source and object stayed unchanged.

[Loaded imports](raw/imports.tsv) has 2863 rows including 489 project modules in the auditor's imported environment. [Proof trace](raw/trace.tsv) lists each reached project declaration with its owning module. [Preservation check](raw/preservation.txt) records the final hashes and checks of the 157 original source/object pairs, including the prior audit. [File digests](SHA256SUMS) cover the two new sources, manifests, final receipts, this crosswalk and audit evidence.
