# Lean proof index and formalization

Use the [numbered-result proof index](Recent-coverage.md) to find each Lean statement, source package, and replay record for the [monograph](../Invariants-and-Universality.pdf). [Supplementary proof components](Supplementary-components.md) also identifies auxiliary results and examples. The 439-result index covers printed result numbers with at least one linked named Lean theorem or lemma whose check was recorded as successful. The [individual rows](Recent-coverage.md) specify which printed clauses the declarations prove. Of the 463 numbered results other than four supplementary numbered remarks, 439 are indexed, including the two with correspondence caveats described below. The 24 results 8.12.1–8.12.2, 8.12.4–8.12.5, 8.13.1, A.2.2 and A.4.8–A.4.25 have no indexed Lean declarations. The rows distinguish proofs conditional on an assumption about the actual objects of Lean from proofs about an explicitly represented set-theoretic model satisfying its own axioms. For example, the proof index identifies the model-internal determinacy version of §3.2.2 separately from its ordinary ZFC proof; an internal proof concerns objects in a represented model. In contrast, §8.5.5 uses the ambient hypothesis `FullHistoryNaturalAD` in [the degree-law proof](verified/post-halfway/IUPrintedDegreeLaws855Fused.lean#L20127), about arbitrary payoffs on Lean’s natural-number sequences and strategies depending on the full finite move history. It yields a conclusion about the actual degree set under that hypothesis. Neither makes determinacy an additional axiom of Lean. In §§3.2.2 and 3.2.3 some printed clauses still lack an identified matching declaration. Original checks and source review are not the same as repeating the checks in a separate verification environment; not every package has undergone that independent replay. It does not imply verification of every unnumbered passage, peer review, or registration with Palomar (an external Lean proof registry).

## Finding the proof you need

| Location | What it contains |
| --- | --- |
| [Numbered-result proof index](Recent-coverage.md) | Printed result numbers, named Lean declarations, checked scope, verification evidence and replay instructions. Start here. |
| [Supplementary proofs](Supplementary-components.md) | Auxiliary results, examples and numbered remarks; these are outside the numbered-result count. |
| [Archived component records](Checked-components-history-01.md) and [historical source notes](Historical-source-notes.md) | Original component descriptions and checking evidence; statements about missing steps are historical, not status reports on the full book. |
| [preserved-codex/](preserved-codex/) and [preserved-pro/](preserved-pro/) | Separately preserved proof packages. The directory names identify source provenance, not different assurance levels; Numeric prefixes usually concatenate the printed result number (e.g. `341` for §3.4.1, `4101` for §4.10.1); they are not uniquely decodable in general. Follow the index rather than guessing a directory. |
| [verified/](verified/) | Additional checked modules grouped for replay; the name is not an assurance distinction from the other directories. |
| [source-holds/](source-holds/) | Original source packages retained for provenance and exact dependencies. |
| [weiss-A13/](weiss-A13/) | The package for Theorem A.1.3. |
| [transport/](transport/) and [transport-endpoints/](transport-endpoints/) | Transport proof groups and separate theorem-specific transport packages. |
| [Replay inventory](Replay-availability.tsv) and [source-map manifest](Source-replay-manifests.json) | Per-result replay routes and additional dependency maps; see the [guide](Source-replay-guide.md). |

A **Lean declaration** is a named definition or theorem in a `.lean` file. An **endpoint** is the named declaration used for comparison with a printed theorem. A **provider** is a source module or package imported by another proof. A **pin** fixes the exact version by Git revision, blob or checksum. A **receipt** is saved output from a specific check. A **client** is a small module checking the imported statement or its axioms. “Whole” in package names refers to the intended numbered-result scope rather than one proof component; it does not certify complete printed-clause correspondence. Use paths, not bare module names, when citing sources. The `verified/` groups and hash-suffixed file names preserve original separate sources and build orders; directory names such as `halfway` are identifiers, not mathematical or assurance categories.

## What a check establishes

| Check | Meaning |
| --- | --- |
| Source compilation | The selected Lean files and imports were accepted by Lean. |
| Named kernel replay | The selected compiled module's declarations are rechecked by the kernel. |
| Statement comparison | The named declaration is compared with the printed mathematical statement, including its hypotheses and quantifiers. |
| Axiom check | The declarations are checked for their axiom dependencies. |
| Independent reproduction | A distinct environment repeats the recorded checks; the procedure and scope matter. |
| Static dependency plan | The source identities and import order can be resolved; no proof check has taken place by constructing the plan. |

These are different kinds of evidence, not interchangeable grades. Read each row's linked verification record for the checks actually reported.

## Replay

Use the unmodified distribution of Lean **4.35.0** (called stock Lean here). The committed Lake manifest pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages. The top-level `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` identify the compiler, dependencies and library paths; they do not define a single build target for the whole monograph.

Proofs are organized into independently replayable source groups and standalone packages. There is no single replay command for the entire monograph. Follow the live command or package instructions linked from the proof index. The [source replay guide](Source-replay-guide.md) and [route inventory](Replay-availability.tsv) provide the current procedure for every numbered result, distinguishing existing replay commands, statically validated source-recompilation plans, and package-specific procedures. The historical source records preserve the verification evidence and original input identities; some are not standalone runnable recipes. Use the [step-by-step example for §2.1.1](Source-replay-guide.md#one-result-source-plan) to prepare a replay. The top-level `replay.sh` supports the following groups; run these commands from this directory.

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

The source build orders and theorem-specific verification records describe the checked inputs and axiom dependencies. The numbered endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. A successful source compilation means Lean accepted the selected sources and imports. A separate named kernel replay rechecks declarations from compiled objects; independent checker or exported-comparator results are further checks when explicitly recorded. Source audits and static dependency plans are not proof replays. Not every package has all these checks; consult the individual verification record. Third-party code notices and proof provenance are included alongside the relevant sources.
