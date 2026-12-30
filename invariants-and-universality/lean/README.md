# Lean proof index and formalization

Use the [numbered-result proof index](Recent-coverage.md) to find each Lean statement, source package, and replay record for the [monograph](../Invariants-and-Universality.pdf). [Supplementary proof components](Supplementary-components.md) also identifies auxiliary results and examples. The 433-result index covers printed result numbers with at least one linked named Lean theorem or lemma whose check was recorded as successful. The individual rows specify which printed clauses the declarations prove. They distinguish proofs conditional on an assumption about the actual objects of Lean from proofs about an explicitly represented set-theoretic model satisfying its own axioms. In §§3.2.2 and 3.2.3 some printed clauses still lack an identified matching declaration. Original checks and source review are not the same as repeating the checks in a separate verification environment; not every package has undergone that independent replay. It does not imply verification of every unnumbered passage, peer review, or registration with Palomar (an external Lean proof registry).

## Finding the proof you need

| Location | What it contains |
| --- | --- |
| [Numbered-result proof index](Recent-coverage.md) | Printed result numbers, named Lean declarations, checked scope, verification evidence and replay instructions. Start here. |
| [Supplementary proofs](Supplementary-components.md) | Auxiliary results, examples and numbered remarks; these are outside the numbered-result count. |
| [Archived component records](Checked-components-history-01.md) and [historical source notes](Historical-source-notes.md) | Original component descriptions and checking evidence; statements about missing steps are historical, not status reports on the full book. |
| [preserved-codex/](preserved-codex/) and [preserved-pro/](preserved-pro/) | Separately preserved proof packages. The directory names identify source provenance, not different assurance levels; numeric prefixes usually encode the printed result number (e.g. `341` for §3.4.1, `4101` for §4.10.1). |
| [verified/](verified/) | Additional checked modules grouped for replay; the name is not an assurance distinction from the other directories. |
| [source-holds/](source-holds/) | Original source packages retained for provenance and exact dependencies. |
| [weiss-A13/](weiss-A13/) | The package for Theorem A.1.3. |
| [transport/](transport/) and [transport-endpoints/](transport-endpoints/) | Transport proof groups and separate theorem-specific transport packages. |
| [Replay inventory](Replay-availability.tsv) and [source-map manifest](Source-replay-manifests.json) | Per-result replay routes and additional dependency maps; see the [guide](Source-replay-guide.md). |

A **Lean declaration** is a named definition or theorem in a `.lean` file. An **endpoint** is the named declaration used for comparison with a printed theorem. A **provider** is a source module or package imported by another proof. A **pin** fixes the exact version by Git revision, blob or checksum. A **receipt** is saved output from a specific check. A **client** is a small module checking the imported statement or its axioms. “Whole” in older package labels refers to the numbered result rather than one proof component; it is not a separate kind of Lean verification.

## Replay

Use the unmodified distribution of Lean **4.35.0** (called stock Lean here). The committed Lake manifest pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages. The top-level Lake files configure the dependencies and library paths; they do not define a single build target for the whole monograph.

Proofs are organized into independently replayable source groups and standalone packages. There is no single replay command for the entire monograph. Follow the live command or package instructions linked from the proof index. The [source replay guide](Source-replay-guide.md) and [route inventory](Replay-availability.tsv) provide the current procedure for every numbered result, distinguishing existing replay commands, statically validated source-recompilation plans, and package-specific procedures. The historical source records preserve the verification evidence and original input identities; some are not standalone runnable recipes. The top-level `replay.sh` supports the following groups; run these commands from this directory.

| Group | Command | Source |
| --- | --- | --- |
| Group universality | `bash replay.sh group` | [group/](group/) |
| Borel equivalence relations and marked families | `bash replay.sh marked` | [marked/](marked/) |
| Measure extensions | `bash replay.sh measure` | [measure/](measure/) |
| Ordinal restriction calculus | `bash replay.sh ordinal` | [ordinal/](ordinal/) |
| Product and Monge transport | `bash replay.sh product-monge` | [transport-endpoints/one-target/](transport-endpoints/one-target/) |
| Sparse and bounded-block graph universality | `bash replay.sh sparse` | [sparse/](sparse/) |
| Transport | `bash replay.sh transport` | [transport/](transport/) |
| Graph embeddings preserving vertex degrees | `bash replay.sh valency` | [valency/](valency/) |

These commands check only their designated source groups. For the other transport endpoints, use the [separate replay commands](transport-endpoints/#source-replay). The proof index also identifies the commands for groups under [verified/](verified/) and for individual source packages.

Build groups separately: some intentionally use the same Lean module names with different purposes. The initial dependency/cache installation needs a network connection and additional disk space. Allow at least 128 MiB of free project-output space for the sparse source replay, in addition to Lean’s standard libraries and the pinned Mathlib dependencies. If reusing an existing checkout, set `IU_MATHLIB_LEAN_PATH` to the exact pinned, prebuilt Lean library paths (on a configured pinned checkout, the value printed by `lake env printenv LEAN_PATH`, a colon-separated list on Unix).

The source build orders and theorem-specific verification records describe the checked inputs and axiom dependencies. The numbered endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. A successful source compilation means Lean accepted the selected sources and imports. A separate named kernel replay rechecks declarations from compiled objects; independent checker or Comparator/export results are further checks when explicitly recorded. Source audits and static dependency plans are not proof replays. Not every package has all these checks; consult the individual verification record. Third-party code notices and proof provenance are included alongside the relevant sources.
