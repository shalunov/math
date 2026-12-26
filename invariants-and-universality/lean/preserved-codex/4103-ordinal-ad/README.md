# Corollary 4.10.3 · checked partial source

The whole corollary remains open. This package contains new Lean proofs on the exact supplied membership model. The type is `IU4103.target`. There is no proof declaration named `IU4103.simultaneousAttainment`.

[Printed setting and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/transfinite.tex#L2128-L2282) · [finite-cap induction](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/prologue.tex#L204-L279)

## Inputs and verification

The only external project input is the supplied `IU4102.lean`, 6,827 bytes, SHA-256 `a85012e73828479b19f44b5d47f043a1c5eb90c3e3262c5cfc68e53e7e1c01c3`, Git blob `13e16c082b20a44f16637b912acc52eb50ab4d5c`. It imports only Init. Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` suffices. The requested Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` is unnecessary here. No protected proof files enter the graph.

Run `bash check.sh` with the pinned Lean tools on PATH. The original run is in `original.log`. `source.sha256` and `modules.txt` specify exact source and dependency order. `IU4103Audit.lean` prints the target, principal intermediate definitions, all new theorem types and the axiom sets of 279 named declarations, including the supplied definitions. The axiom reports use only propext, Classical.choice and Quot.sound. The command `leanchecker --fresh -v IU4103Audit` checks the transitive closure in an empty kernel environment.

## Reusable proof for a fixed vector

The minimum import for the fixed-vector construction is `IU4103Upper`. Its exact dependency order is IU4102, IU4103Internal, IU4103Graphs, IU4103Prefix, IU4103Interval, IU4103Upper. The checked head `IU4103.fixedVectorUpperOfGeometry` returns one internal K before quantifying over every U and every class. For a supplied internal family P of rank relations, it constructs K via separation and replacement, proves the intersection identity for arbitrary U, derives reverse and empty interval cases, proves each individual quotient embedding by composition, and proves the upper bound via the top singleton embedding. This uses `IU4103.PrefixGeometry` as a scoped mathematical hypothesis. It does not prove that the supplied tower has this geometry.

## Internal optimization results

* `finiteRunningUnions` chooses the index injection once for all capped systems. `competingSet` and `exceptionalSet` use first-order formulas for the actual admissibility and embedding predicates.
* `capUniverse`, `nextCaps`, `cofinalSequence` and `capRecursion` supply the set of all finite cap lists, its extension operation, cofinal sequences from the original height injection, and internal recursion for any causal membership formula on the stage records.
* `zeroStage`, `successorVector`, `limitVector`, the two preservation and reach lemmas, and `smallTargetAttained` prove the indicated stage facts, including actual attainment of a high cut at a finite contributing stage once the caps cover a small target.
* `tailExists` constructs the interval ordinal and its graph by internal foundation and replacement. `tailAntitone`, `preceding` and `leastCost` turn endpoint coverage into actual minimality using IU4102.le.
* `targetCoding`, `targetRanks` and `secondAlternative` reduce the second alternative to countability of internally well-orderable families of subsets of omega.
* `upperFromCoverage` assembles the conclusion with explicit hypotheses for the prefix geometry and an admissible vector covering the endpoints.

## Remaining proof obligations

In the scope below all names are from the supplied definitions and these checked modules. The following are types of missing results only. They are not declared facts or additional hypotheses of the target.

```lean
open IU4102 IU4103
universe u
variable {V : Type u} [Membership V V]

-- Forward intervals of the genuine internal tower
#check (ZF V → ∀ w a L C E Q : V, omega w → AD w → ord a →
  ¬ void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
  ∃ P, PrefixGeometry Q a P)

-- Specialization of the causal table to the finite-cap induction
#check (ZF V → ∀ w a L C E Q θ R : V, omega w → AD w → ord a →
  ¬ void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
  ord θ → rules R θ → countablyManyNoMaxTargets w Q a R →
  ∃ j, adm Q a θ R j ∧ covers Q a θ R j)

-- Internal regularity
#check (ZF V → ∀ w : V, omega w → AD w → countableWOReals w)
```

The first obligation needs a real internal prefix system, its separating top and its forward restricted quotient injection. The second needs the actual stage formula, downward closure of allowed lengths, preservation of original rules at successors and limits, the last-block compression argument retaining reachability, and induction combining those results. The third needs the internal AD proof of countability. None of these can be supplied by an ambient Borel or classical-choice argument.
