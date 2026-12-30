# Two transport endpoints

This directory contains complete Lean proofs of two numbered theorems.
The verification source is pinned at
[8b49197a](https://github.com/shalunov/math/tree/8b49197a581e31377c7a8b7df946a8bd8f20e68a/invariants-and-universality/lean).
The proof-source pin preserves the original verification inputs. The theorem links below refer to the current monograph.
See the [complete proof index](../Recent-coverage.md) for other numbered results.

| Theorem | Final Lean endpoints |
| --- | --- |
| [13.3.2 — Exact attainment criteria for Borel moment constraints](../../Invariants-and-Universality.pdf#nameddest=theorem.13.3.2) | `InvariantsUniversality.Transport.BorelTests.measurable_tests_unrestricted_iff`, `measurable_tests_diffuse_iff` |
| [14.4.1 — Exact worst deterministic shortfall with a spare-coordinate embedding](../../Invariants-and-Universality.pdf#nameddest=theorem.14.4.1) | `InvariantsUniversality.Transport.OneTarget.one_target_fairCantor` (full statement); also `one_target_exact_worst_gap` and `one_target_all_three` for any atomless standard Borel spare |

13.3.2 treats all Borel input relations, not just equivalences: it
characterizes arbitrary feasible bounded Borel tests and, separately,
the single allowed-open-set test with equal marginals. The second endpoint
imposes diffuse marginals exactly as in the printed second clause.

14.4.1 proves the two exact worst-shortfall equalities and all three
attainment assertions for analytic order, including a branch with
atomless conditional laws of the actual point given the forward reading.
The protected map need only be an injective Borel map. The fair Cantor
law is checked by the exact masses of all prefix cylinders. The conditional
law and replay use rational conditional distribution functions, not a
sampler hypothesis or a formal axiom.

## Source replay

Use stock Lean **4.35.0** (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and the existing Lean
workspace's Mathlib pin
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Set
`MATHLIB435` to that locally built Mathlib checkout and
`LEAN435` to its matching Lean executable if not on PATH.

```sh
bash replay.sh measurable-tests
bash replay.sh one-target
```

The default cold-source modes check the exact public source closure before
rebuilding it into a temporary output, then check the endpoints and their
axiom receipts. They assume the stock Mathlib modules are already installed;
they do not fetch anything. In a prebuilt workspace, set
`IU_PUBLIC_LEAN_PATH` to the matching public artifact paths and give
`warm` as the second argument to check the new modules only. Public source
bytes are hash-checked in both modes. `IU_PUBLIC_SOURCE_ROOT` can select an
identical pinned source tree when this directory is unpacked separately.

The two lanes have separate output directories. The measurable-tests lane
constructs an additive, local `E0CompactConverse` overlay from the fixed
earlier module and does not overwrite the public original. The one-target
lane uses `JPCube` only for the pre-existing normalized fair law. Nothing in
this directory publishes compiled objects. Fresh warm replay of both lanes
reports only `propext`, `Classical.choice` and `Quot.sound` for all 26
audit entries; this is not a hosted Comparator or Registry result.
