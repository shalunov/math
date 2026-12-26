# Choosing small tests, §8.9.2

**Partial proof. The unrestricted numbered lemma remains open.** This source delta is for the original membership language of IU.SmallTests. Its direct frozen import is IU892MCategory. It adds no field to ZF, AD, Probability, Prefix, ManyThin or Avoids.

The [printed text](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1391-L1453) is pinned to blob 2cc034353cd9a50c6549fd7924becdadce71f143. The directory printed includes the lemma, proof through the final intersection, standing foundations and choice passage. Evidence for the whole file and project pins is in evidence/book.tsv.

## First outstanding statement

In namespace IU.SmallTests.DMeasure, with M an arbitrary type carrying L.Structure, this implication has no proof here.

```lean
∀ {w c mu a k : M}, ZF M → Omega w → AD w → CantorSpace c w →
  Probability mu c w → Sub a c → Closed k c w → ¬ NullBorel mu k c w →
  NoPointMass mu k c w → Fine mu k w →
  ∃ v, Closed v c w ∧ Sub v k ∧ (Sub v a ∨ DisjointIn v a) ∧ ¬ NullBorel mu v c w
```

This is the positive closed monochromatic piece needed from a measure game. The theorem failure_diffuse proves unconditionally from failure of Completed that such a positive closed k exists with every such v null. It proves the point mass and cylinder bounds on k for the same arbitrary law. In completed_of_closed_pieces the argument called pieces is visibly conditional. No winning-strategy proof for that argument has been supplied. The one-step Cylinder.positiveAt_split is a rational decomposition of measures on the two actual children. It alone does not settle the game.

## Crosswalk

The following are checked results. Each short module suffix refers to src/IU892D followed by the suffix and .lean. Endpoint types appear in the named compiler logs and in evidence/IU892DAudit.log. Names are under IU.SmallTests unless further qualified.

| Print | Modules and endpoints | What is proved |
| --- | --- | --- |
| 41–63 and 122–134 | PairFinal, Scripts, Branch, Koenig, BaireCatUnion | Internal enumerations of words, pairs and finite scripts. A progressive tree has a branch by least moves and formula induction. The bounded branching version prunes to arbitrarily long extensions. Internal Cantor Baire and countable closure of meagerness use the frozen real-choice result where needed. |
| 1392–1394 and 1417–1424 | Game, Capture, First, Second, Paste, Regularity | BM.local_game constructs the payoff on pairs of internal natural streams. Opponent histories index nowhere dense exceptions. A winning strategy gives one meager side locally, and real codes for these witnesses are pasted over all words. arbitrary_baire proves BaireIn for every subset of the same internal Cantor space under ZF and AD. raw_test_baire applies to arbitrary test sections. all_word_test_capture removes the previous BP premise. |
| 1405–1424 | AvoidIndex through AvoidPrefix, Grouped, CategoryMeet, Category | category_last_fraction transfers actual list-position bounds using a point in each cylinder outside the exceptional sections. category_grouped assembles both choice streams and isolates the common large set needed for preceding variables. CategoryPrefix.initial_meet works when each tag has countable closure. category_select proves the entire list selection rule for every internally finite all-category prefix, including the empty prefix. It does not cover a prefix containing a measure tag. |
| 1412–1416 | MeasureHull, MeasureOpen, MeasureBudget, MeasureLimits, EnvelopeExtrema, PositiveClosed, Failure, Diffuse | Matching Borel cuts are equivalent to Completed. On completed sets, OuterNull is equivalent to a null Borel hull. The model has simultaneous countable closed and open envelopes for all subsets. A positive countable intersection of opens contains a positive closed set, by retaining a fixed strict bound at every finite stage. The complement of the two lower envelopes for a set and its complement gives the reduction stated above. |
| 1426–1430 | BinPaths, ThinFibers, ManyPaths, Separate, Growth | Removing the meager node preimages leaves paths through usable nodes on a comeager part of the cylinder. Removing the fibers of any internal finite list still leaves another path. Arbitrarily long lists of distinct paths have distinct prefixes at every sufficiently large depth. Growth.usable_growth returns an injection from every prescribed model natural into the actual usable bins for all sufficiently large levels. This proves the bounded-width contradiction by its contrapositive. |
| 1432–1437 | PowerCard, UnaryRaw, UnaryCond, Rate, Half, UnaryCode, UnaryBank, FirstInput | At budget denominator d use j = d + 1 and one fixed q with 2/q below 1/j, with intended marker rate 1/q. The raw list enumerates every q-valued labeling bijectively. E contains precisely the bins labeled zero. Retain the positions of mass at most 1/j, a strict bound below 1/d for positive d. The empty test ensures a nonempty conditioned list. Model real codes preserve empty tests and repeated positions. DMeasure.first_input packages the simultaneous banks from the actual t and the chosen cylinder, using the given internal denominator schedule. |
| 1439–1446 | Compact, PointMasses, Thin, Colors, WordCard, Rectangle, ColorList, Fixed, ColorCode, ColorBank, SecondInput | The point masses are internally countable by least isolating word and budget codes. They form a Borel set. Persistent heavy cylinders in the remainder would yield a positive singleton. One finite palette per budget is fixed across levels. Every labeling is listed once. The relation is Borel and each section obeys the strict reciprocal bound. DMeasure.second_input applies Avoids to that very atom set and records the large thinness and avoidance events separately in the given prefix. DMeasure.match_iff reads the exact color condition. |
| 1448–1451 | FirstInput, SecondInput, frozen Intersection | Both inputs preserve the chosen positions under ReadBank and give the actual nonmeager sections if Selected holds. The original first_intersection and second_intersection remain unchanged. Their signatures are included for reference. |

All quantification over functions, tests, rational cuts, ordinals, histories and choices is over the membership structure's objects. No external standardness, transitivity, definability of the arbitrary input maps or external measure is required. The input Q to the two bank endpoints is any internal function on omega giving denominators. These endpoints are before the summable budget allocation. They impose no summability or success condition on Q.

## Other remaining steps

* Prove countable closure of OuterNull at probability tags and the bounded-convergence and Markov step for the original finite positions. This is needed for the unrestricted ordered selection induction, including mixed prefixes.
* Prove the finite counting estimates. In particular, prove that at least half the raw mass remains under the first filter, then prove the required miss bounds and the fraction limits for both lists. List enumeration, nonemptiness, usable-bin growth and the acceptance equivalences do not supply these estimates.
* Apply the ordered rule on all cylinders, allocate and sum the budgets, and supply the simultaneous coverage and costs for the original null intersections. The separate large sets in second_input still require combination.
* The implication ZF M → printedSentence.Realize M would finish by the frozen exact_target. No such implication has been established. No separate lemma or numbering credit is claimed.

## Verification and reuse

The archive contains 104 new normal Lean sources with their compiler and named kernel logs, including the audit module. The 103 mathematical modules contributed 563 logical declarations to the audit. Lean.collectAxioms checked every such name transitively against propext, Classical.choice and Quot.sound. The audit module adds no mathematical claim. See evidence/axioms.tsv and the audit receipt.

The build used Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The source files set warningAsError and disable implicit variable introduction. The compiler ran with --trust=0. Each new module passed its own leanchecker -v invocation. Compiler and kernel logs record the commands, hashes and exit statuses. No old proof source was rebuilt or kernel-replayed. No objects are shipped.

The exact frozen input is IU-8.9.2-Internal-Partial-6fcbf32.zip, 726585 bytes, SHA-256 59399dcaa1466e4eca14b165c559faee6e0cc3f20ab01fa26076797948be069c. Its 30 non-audit objects are loaded unchanged. evidence/frozen.txt records the three read-only archive comparisons against the original source and object pairs. The older outer §8.9.2 and unrelated §2.3.2 packages are not imports. No original archive is embedded here.

evidence/new.tsv gives the source and object hashes, direct imports and log hashes in build order. evidence/dependencies.tsv gives 2651 source and object identities. Paths use the archive root for delta, the frozen package root for internal892, the named package root for stock packages, and the Lean source repository and toolchain distribution respectively for Lean source and object paths. The revision for internal892 is its archive SHA-256. All 2547 pre-existing dependency rows were matched to the previous ledger, including source, imports and object hashes. The audit module's own row is appended from its direct imports. Binary hashes are in evidence/tools.tsv.

Run `python3 verify.py` from the extracted directory, or pass the archive path to that script for a read-only integrity check. Reuse requires the unchanged frozen objects on LEAN_PATH alongside the pinned packages. Put an empty build directory first on LEAN_PATH, run the compiler commands from src in evidence/new.tsv order and use the recorded module names for the separate kernel checks.
