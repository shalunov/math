# Hyperfiniteness for nilpotent extensions of finitely generated nilpotent groups

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000296.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000296&version=1)

When a countable group acts by Borel maps on a standard Borel space, two points are equivalent if a group element takes one to the other. Can we recover that orbit relation by building up from finite Borel equivalence classes, with no exceptional points? Weiss asked this for actions of all countable amenable groups.

The note answers yes whenever the group has a nilpotent normal subgroup and the quotient is finitely generated and nilpotent. The normal subgroup can have infinite rank and the action can have stabilizers. In particular, the result applies to the restricted wreath product of two integer Heisenberg groups. The proof constructs finite Borel pieces at two scales and shows how to glue them without losing control of their size when stabilizers vary.

The paper explains how this extends the reach of [finite-asymptotic-dimension methods](https://arxiv.org/abs/2009.06721) and credits the related [work on metabelian groups](https://prove2.me/missions/Countable_Metabelian_group_actions_and_hyperfinite_equivalence_relations). It does not settle Weiss’s question for all countable amenable groups.

[PDF](nilpotent-extensions.pdf) · [TeX source](nilpotent-extensions.tex) · [BibTeX](CITATION.bib)

## Lean proof of Theorem A

[Challenge](Challenge.lean) states the result using only Lean and Mathlib definitions. [Solution](Solution.lean) proves the same statement without importing the challenge. For a countable discrete group, it suffices to assume that each translation is measurable: its inverse is translation by the inverse element. The output is an increasing sequence of equivalence relations, each Borel with finite classes, whose union is exactly the orbit relation. The unsigned PDF is the original 14 December 2026 written proof; its closing note that the argument was not machine-checked describes its status on that date, not the current theorem status. The subsequent Lean proof establishes Theorem A with the same hypotheses and conclusion, using some different auxiliary constructions (see the fidelity notes in [formalization.yaml](formalization.yaml)). [PALOMAR-2026-12-19-000296 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000296&version=1) records verification of [commit `8bfe472`](https://github.com/shalunov/math/tree/8bfe47279b761996a07dea4f908282d5d6e80782/borel-hyperfiniteness) on Lean `v4.35.0`; the current Challenge, Solution, all six BorelProof modules, comparator, toolchain and dependency manifest match that revision.

| Proof module | What it establishes |
| --- | --- |
| [Exhaustion](BorelProof/Exhaustion.lean) | Finite Borel classes, Borel saturation and orbit exhaustion from eventual agreement. |
| [Two scales](BorelProof/TwoScale.lean) | How to glue two families of covers and count the failures left at successive stages. |
| [Polynomial growth](BorelProof/Polynomial.lean) | The packing bound needed for finitely generated nilpotent groups. |
| [Kernel](BorelProof/Kernel.lean) | Finite colorings and barriers that tolerate varying point stabilizers. |
| [Stabilizers](BorelProof/Stabilizers.lean) | Countably many regions with shared lifts of generators of the projected stabilizer. |
| [Clusters](BorelProof/Clusters.lean) | A bound on nearby anchors and the final construction of the orbit exhaustion. |

[Formalization details, sources and AI use](formalization.yaml) · [Credits](NOTICE) · [Reproduction instructions](../README.md#reproduce)
