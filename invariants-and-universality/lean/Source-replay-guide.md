# Recompiling a proof from the numbered-result index

1. Find the printed result number in the [numbered-result proof index](Recent-coverage.md).
2. Open the linked Lean declaration and verification record. The checked scope in the row describes the connection to the printed theorem.
3. Use the replay route in that row, or consult the [route inventory](Replay-availability.tsv). Read the linked package instructions before running commands.

A package is a directory of proof sources and its build instructions; a replay group is a separately compiled collection identified by a script argument. Do not mix their object directories: for example, files named `AnalyticHeads.lean` occur in both the marked and transport proof groups. The index's full paths and the selected build order, not the module basename, determine which source a replay uses. See the [directory map](README.md#finding-the-proof-you-need).

For the automatic planner you need a local Git checkout (not just a ZIP archive) and Python 3. To run the emitted commands, you also need Bash on a Unix-like system, the pinned Lean toolchain and Lake dependencies described below. Run from `invariants-and-universality/lean`.

## One-result source plan

The script [`source-replay-plan.py`](source-replay-plan.py) is a **static command generator**, not a proof checker. Run it from `invariants-and-universality/lean` after checking out the repository. The planner reads committed files; local edits are not included. For example, the inventory lists a 24-module static plan for §2.1.1 (not a new compilation):

```sh
python3 source-replay-plan.py 2.1.1 > /tmp/iu-211-replay.sh
```

The checked-in route inventory has the following categories:

| Route | Results | How to proceed |
| --- | ---: | --- |
| `existing-command` | 247 | Use the printed existing replay command. |
| `manifest-plan` | 169 | Read and run the generated source-compilation plan. The plan is statically validated, not a new successful compilation. |
| `documented-package-procedure` | 23 | Follow the linked package's own instructions (the automatic planner cannot produce its complete command sequence). |

For the second route, the planner resolves the imports of each selected source using recorded source-order and dependency tables and the committed source identities. Where a manifest does not list an import, it may use a uniquely identified module within the same package. It will not silently select an ambiguous source or replace a deliberate local library modification with upstream Mathlib. When the planner cannot resolve all sources it prints a diagnostic and exits with status 2; a partial plan is not a full replay. None of the three route labels asserts that every original check has been repeated.

In the example, the inventory row identifies `preserved-codex/211/src/IU211Rowcore.lean` and a 24-module plan. An emitted script begins with pinned revision checks and creates its own isolated source and object directories. Successful plan generation alone only indicates that the source mapping is resolved.

Use `--json` to examine the selected module names, exact repository paths, Git blob identities, and originating source manifests, or `--inventory` for all numbered results. `--revision COMMIT` selects a particular commit in the local Git repository, defaulting to `HEAD`; `--repo PATH` specifies the repository root. The planner uses only committed Git objects. The companion [source-map adapters](Source-replay-manifests.json) name additional original public manifests and explicit source pins for particular package layouts; an alternate adapter map can be supplied using `--mapping PATH`. A selected dependency that deliberately replaces a stock-library module is not silently treated as stock; use the original package-specific source-order procedure instead. It does not read compiled objects, invoke Lean or Lake, run a package script, or download anything. Its source plans are checked for dependency order and ambiguous module versions, using the source imports, not the original compiled-object cache.

For example, from this directory in a Git checkout:

```sh
python3 source-replay-plan.py 2.1.1 --json
python3 source-replay-plan.py --inventory
python3 source-replay-plan.py 2.1.1 --revision HEAD
python3 source-replay-plan.py 2.1.1 --mapping Source-replay-manifests.json
```

Choose either a result number or `--inventory`; revision and mapping options can be combined with a result or inventory. `--json` gives machine-readable plan details rather than shell commands. The mapping file is read locally, but all files it identifies must be in the selected committed revision. A shell plan includes the pinned dependency checks followed by ordered source compilation and named declaration checks.

## Prepare stock Lean and Mathlib

Install [elan, the Lean toolchain manager](https://lean-lang.org/install/), then install the toolchain specified in [`lean-toolchain`](lean-toolchain). With the `elan` toolchain on `PATH`, use the checked-in [`lake-manifest.json`](lake-manifest.json) for the exact Mathlib and inherited dependency revisions. From this `lean` directory, populate the pinned dependencies and their library cache (network access is needed if they have not been downloaded):

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lean --version
lean --githash
git -C .lake/packages/mathlib rev-parse HEAD
```

The Lean version is 4.35.0, with Git revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. If a revision differs, prepare the pinned checkout rather than using the mismatched environment. The generated commands check the Lean and all pinned Lake dependency revisions, build the imported stock modules as needed, extract only the selected committed sources into a new temporary source directory, and compile each module with trust level zero (`lean --trust=0`) in dependency order to a separate object directory. They then invoke the distribution’s `leanchecker` for each indexed module, rechecking compiled declarations in that module. This checks Lean acceptance and kernel validity of the selected formal statement; comparing it to the printed theorem and checking its axioms are separate steps. A complete generated replay exits successfully and prints the location of its retained source and object directories; a nonzero exit means a check failed. These are proposed commands to run explicitly, not checks already carried out by the planner. Clean builds can be costly, particularly the large consistency proofs in Chapter 13.B. Start with the small 24-module example; no uniform wall-clock or memory estimate is claimed.

Read the generated command sequence before running it. It may build required Lake modules, needs the installed dependencies, and creates temporary source and object files under `TMPDIR` (or `/tmp`). The plan extracts committed source files, not edits to your working tree. The first command below checks shell syntax only; the second actually runs the checks:

```sh
bash -n /tmp/iu-211-replay.sh
bash /tmp/iu-211-replay.sh
```

Give the generated shell script a distinct filename for each desired plan. Each invocation of that script creates a fresh `iu-source-replay.XXXXXX` temporary directory and prints its location at the end; its `src/` and `obj/` directories are retained for inspection. Remove that temporary directory when no longer needed. An existing replay-group command uses the group's own script and cleanup behavior instead. The planner does not change proof source files or verification evidence. It does not claim byte-identical `.olean` reproduction, recreate an original environment's object hashes, or claim that a freshly compiled endpoint has exactly the same compiler flags or all the auxiliary checks recorded for that package originally. In particular, some original checks disable automatic implicits, treat warnings as errors, or run additional statement and axiom clients; the package-specific instructions and original receipts remain authoritative for those stricter procedures. Follow them when the goal is to reproduce an original full verification rather than recompile the indexed source endpoints.

## Replay inventory

The TSV has one row per numbered result (for example §2.1.1 has status `manifest-plan`, command `python3 source-replay-plan.py 2.1.1`, package `preserved-codex/211` and endpoint `preserved-codex/211/src/IU211Rowcore.lean`): `result` is the printed number, `status` names the route, `route` is the command or package pointer, `documentation` gives instructions, `detail` explains the selection, `packages` lists source packages, and `endpoints` lists source paths.

- `existing-command`: the planner identified a replay script whose build order contains the selected sources; it prints the existing command.
- `manifest-plan`: the planner has a complete static source-dependency plan and prints generated shell commands. This is not evidence of a new successful replay.
- `documented-package-procedure`: the package has its own instructions; follow those instead of assuming an automatic command exists.

The planner prints an existing command or generates a complete source plan when it can resolve all dependencies; on an unresolved route (including one requiring package-specific instructions) it prints a diagnostic and exits with status 2 rather than a speculative command.

The [source-map JSON](Source-replay-manifests.json) maps a package path (relative to `lean/`) to lists of additional source-order tables or explicit dependency records used to resolve its imports. It is input to the planner, not a verification receipt.

## Other package layouts

Some packages supply their own scripts, composite source maps, split manifests, external provider pins, or exact ordered module lists. Use those instructions rather than substituting a same-name file. For the complete list of package-specific procedures, consult the rows marked `documented-package-procedure` in the [replay inventory](Replay-availability.tsv). Follow the linked procedure for each result; use the other inventory routes when an existing command or complete static source plan is supplied.

If neither the automatic planner nor the package instructions provide a complete route, the original recorded verification still describes what was checked. It is not a substitute for a portable rebuild recipe. The inventory identifies the unresolved mapping rather than presenting a guessed command. A missing mapping in this planner does not establish that the necessary source is absent from the repository: it can instead mean that the separately preserved formats or original provider layout need an explicit adapter.
