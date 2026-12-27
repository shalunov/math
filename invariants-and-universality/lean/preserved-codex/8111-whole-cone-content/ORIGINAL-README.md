# Theorem 8.11.1 · Cone content

Import `I8111Result`. The joint endpoint is `IU8111.cone_content_8_11_1` at `src/I8111Result.lean` lines 37–44. The [printed setup, statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1680-L1744) have label `inv:t:content` and source blob `2cc034353cd9a50c6549fd7924becdadce71f143`.

Both implications are over the same arbitrary `IU823FO.Model`. Under internal AD the law holds for every family. Under internal DC it holds for Borel incidence with internally countable sections. Each conclusion supplies one real for the common strict upper cut and one cone base. At every degree above the base the cut of the admissible content agrees with the cut of the outer infimum at all internal dyadic precisions. The DC conclusion requires neither AD nor a determinacy or choice hypothesis on the outer model. The two implications can be used independently.

Families are sets of incidence pairs of whole degrees and reals. For input as family graphs, `IU8111.cone_content_graph_ad` and `IU8111.cone_content_graph_dc` give the incidence set and the common cut. The DC graph hypotheses are on the relation evaluated at the degree of x and the real y. The unchanged `IU8111.incidence_value` identifies the fiber at each unique graph value. No choice of degree representatives is required.

The existing `Delta` uses open covers of the union above a degree and the fair-coin counts of distinct cylinders at every finite level. `Content` uses oracle enumeration and computable measure, with separate program witnesses. `content_iff`, `mass_iff` and `admissible_program` relate the two presentations of admissibility. All natural numbers, histories, reals, strategy graphs and measure cuts use the model's own sets and arithmetic, including when its omega is nonstandard.

## Proof guide

* `I8111Tail` through `I8111Local` lift one matched announcement. Each cut from the reply onwards belongs to the finite trace. After a lock, permanence identifies the first witness, the original forced residual gives the earlier letters and negative lifts agree under truncation. With no lock, a pending tail gives an internal sequence of descending ranks, ruled out by Replacement and Foundation. Positive lifts then give one coherent family. The diagonal graph `thread` reads each digit from a sufficiently long member. Its projections, adherence and both payoff marks are proved. The local lemma uses actual obedience before the ask.
* `I8111Uniform` through `I8111Global` derive that earlier obedience from the projected strategy. The policy uses the selected announcement and a fixed internal order on the alphabet. Causality gives consistent finite level maps. `Zero.global_lift` has no extra compatibility hypothesis.
* `I8111Goals` through `I8111Safe` treat the other side. The actual finite response table defines the goal of retaining an ambient cone. In the attractor the strategy forces a first hit, with a coded response and forced intervening moves. If there is no hit the avoiding tree gives a successful reply. The ensuing continuation follows the arena strategy. `I8111Fixing` and `I8111Cover` give a cover in the original code bank with both lifts, fixing the initial levels through the ask and making the preimage clopen.
* `I8111Decide` through `I8111Internal` descend winners and express by a membership formula the property that every pullback along a projection has an open preimage under a further cover fixing any prescribed initial segment. The open case, complement and intersection use actual strategies and covers. `I8111Orbit` through `I8111ClassDC` construct an internal cumulative hierarchy and bound the witnesses for iterated definable relations by first ranks before using set choice.
* `I8111Tower` through `I8111Inverse` build an internal sequence of increasingly long initial agreements. Compatible columns are the limit alphabet. Unique tails on fixed levels yield coherent strategy maps, and whole compatible paths give the two play lifts. Each member of the given countable family pulls back to an open event there. `I8111Sigma` closes the internal sigma family and derives Borel determinacy on the path chart with internal choice.
* `I8111Read` uses continuity of the odd and even coordinate split, actual code evaluation and the original board winner equivalence. `I8111Transfer` uses `board_family_in_relative_model` on the original countable-section projection. All boards use one `Packed.relative` and its proved choice field. Both winners transfer on the matching rows. The resulting `decide_borel_sections` discharges the last game input to the existing lower-cut proof.
* The ban player moves first in the encoding and is II in print. The bound on the extra cost above a/2^k is one grid unit. `block_gives_cover` counts only opponent bit prefixes and covers the cone above the code. `escape_below` therefore supplies I's escape at every point with slack. The strategy bank and computable clopen exhaustion yield `reverse_step`. Refining the dyadic grid absorbs the unit in `lower_cut`. Joining with the upper base gives one base for all tests, including when the infimum is zero.

The external mathematical guide was [Manthe's covering proof](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean/tree/42bc874b2357ca7e7573b31854a0d09761e11e41/BorelDet/Proof), including Zero/lift and Zero/strat. The proof uses the internal game and set language throughout. No ambient Borel determinacy theorem enters the imports. This package covers §8.11.1 only.

## Source and verification records

`source-order.tsv` records every project module in dependency order with imports, source Git blob, source SHA-256 and compiled object size and SHA-256. The first 365 modules are immutable shalunov/math inputs in `inputs/imports.tsv`. Each revision and path selects the public source. The package supplies the remaining 57 production sources and one audit, their objects, all new original logs and the toolchain descriptors. `order.txt` gives their order. The frozen inputs were matched against existing sources and compiled objects without rebuilding. The preceding phase manifests and the graph adapter's original row are in `inputs/`. The previous audit is excluded from imports.

The immediate phase provider is `S8111Result` at `a34145666cef5b56590ce3b9cddf1670a8c93d27`, source blob `e607d4852b35624d93f3d218c1d2ab0cb0a89cbd`, original named log blob `8b4bbb72673d446248aba729c8725a30ea972a54`. The additional graph adapter is `IU8111Families` at `4a3920449e2f988044fcf66924b2bfef306c85f7`, blob `cd22a0c0c84fe3d6dc945b6c9183144f61834e49`. The two branches through RelativeZFC824 and D8111Boards have exactly CohenModel as their common project dependency.

The compiler and leanchecker match stock Lean 4.35.0. The project manifest pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. `check` uses trust zero, warnings as errors and both automatic implicit options disabled. `verify` invokes a separate named leanchecker for each new module. The original workspace search path is recorded in `env`. The production strict logs are empty on success. Each named log identifies its replayed module. `declarations.tsv` and `axioms.tsv` cover 456 declarations and fields, including 289 theorems. All transitive axiom lists are subsets of propext, Classical.choice and Quot.sound.

| Record | Selector |
| --- | --- |
| Result source | src/I8111Result.lean · Git c92a4558ca9154dcfaacef67fefb713ac8d76099 |
| Result receipt | receipts.tsv line 58 · source-order.tsv line 423 |
| Strict and named kernel | logs/I8111Result.log · logs/I8111Result.kernel.log · named Git 90b0509385713d4c75b970951c8a0a04fdd1345f |
| Fixed lift and global lifts | logs/I8111Audit.log lines 265, 472, 778 |
| Closed cover and inverse fixing | logs/I8111Audit.log lines 817, 1431 |
| Determinacy, transfer, DC and graph | logs/I8111Audit.log lines 1469–1502 |
| Full signature | logs/I8111Audit.log lines 1503–1515 |
| Full transitive axioms | logs/I8111Audit.log line 3710 · axioms.tsv line 457 |
| Audit raw log | logs/I8111Audit.log · Git 81668fa6fc9a8770004e86e2321c3ecb5966b7fe |

`SHA256SUMS` covers every other archive member.
