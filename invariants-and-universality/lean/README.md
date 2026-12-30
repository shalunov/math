# Lean proof index and formalization

Use the [numbered-result proof index](Recent-coverage.md) to find each Lean statement, source package, and replay record for the [monograph](../Invariants-and-Universality.pdf). [Supplementary proof components](Supplementary-components.md) also identifies auxiliary results and examples. Numbered-result coverage counts indexed endpoints with recorded successful checks in Lean. The individual rows distinguish checked clauses, ambient conditional statements, and internal-model statements; §§3.2.2 and 3.2.3 identify remaining clause-level correspondence questions. Independent replay coverage is a separate matter: some packages preserve original verification summaries and independently reviewed source without a second replay on the preservation runner. It does not imply verification of every unnumbered passage, peer review, or Palomar registration.

## Replay

Use stock Lean **4.35.0**. The committed Lake manifest pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages.

Proofs are organized into independently replayable source groups and standalone packages. There is no single replay command for the entire monograph. Follow the live command or package instructions linked from the proof index. The [source replay guide](Source-replay-guide.md) and [route inventory](Replay-availability.tsv) provide the current procedure for every numbered result, distinguishing existing replay commands, statically validated source-recompilation plans, and package-specific procedures. The historical source records preserve the verification evidence and original input identities; some are not standalone runnable recipes. The top-level `replay.sh` supports the following groups; run these commands from this directory.

| Group | Command | Source |
| --- | --- | --- |
| Group universality | `bash replay.sh group` | [group/](group/) |
| Borel relations | `bash replay.sh marked` | [marked/](marked/) |
| Measure extensions | `bash replay.sh measure` | [measure/](measure/) |
| Ordinal restriction calculus | `bash replay.sh ordinal` | [ordinal/](ordinal/) |
| Product and Monge transport | `bash replay.sh product-monge` | [transport-endpoints/one-target/](transport-endpoints/one-target/) |
| Sparse graphs | `bash replay.sh sparse` | [sparse/](sparse/) |
| Transport | `bash replay.sh transport` | [transport/](transport/) |
| Valency | `bash replay.sh valency` | [valency/](valency/) |

These commands check only their designated source groups. For the other transport endpoints, use the [separate replay commands](transport-endpoints/#source-replay). The proof index also identifies the commands for groups under [verified/](verified/) and for individual source packages.

Build groups separately: some intentionally use the same Lean module names with different purposes. The initial dependency/cache installation needs a network connection and additional disk space. Allow at least 128 MiB of free project-output space for the sparse source replay, in addition to the stock libraries. If reusing an existing checkout, set `IU_MATHLIB_LEAN_PATH` to the exact pinned, prebuilt Lean library paths.

The source build orders and theorem-specific verification records describe the checked inputs and axiom dependencies. The numbered endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. A local source check is distinct from independent kernel replay or an official export/Comparator result; consult each result’s verification record for the precise checks performed. Third-party code notices and proof provenance are included alongside the relevant sources.
