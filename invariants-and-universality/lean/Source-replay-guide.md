# Recompiling an indexed proof from public sources

For terminology and the directory map, see the [Lean README](README.md#finding-the-proof-you-need). Begin with the [numbered-result proof index](Recent-coverage.md). The final column links the recorded checks and the applicable replay procedure for each named Lean declaration. Read the linked package documentation before running a package-specific command. The different proof packages are not interchangeable: some intentionally retain different sources with the same Lean module name. Do not mix their object directories.

## One-result source plan

The script [`source-replay-plan.py`](source-replay-plan.py) is a **static command generator**, not a proof checker. Run it from `invariants-and-universality/lean` after checking out the repository. The planner reads committed files; local edits are not included. For example, the inventory lists a 24-module static plan for §2.1.1 (not a new compilation):

```sh
python3 source-replay-plan.py 2.1.1 > /tmp/iu-211-replay.sh
```

If the indexed result already has a replay command, or the exact indexed source paths are all in an existing replay group's build order, the script prints that command. Otherwise it tries to construct a source-only dependency plan for every indexed named Lean declaration using recorded file tables, exact identities of imported public sources, and the source import statements. Where an import is not listed in these manifests, a uniquely identified module under that same package may be used at the selected committed revision; this does not reproduce an unavailable original compiled-object fingerprint. It refuses to emit a complete command sequence when a project import has no unambiguous source mapping. Where a package uses special setup or libraries built in several stages, follow its linked original procedure in the inventory instead. The separate [`Replay-availability.tsv`](Replay-availability.tsv) records the outcome of the static inventory at the audited public revision, including the first unresolved mapping for each endpoint. A partial plan is not a complete result replay. Package-specific recipes may cover results for which the automatic planner has no complete mapping.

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

Install [elan, the Lean toolchain manager](https://lean-lang.org/install/), then select the toolchain specified in [`lean-toolchain`](lean-toolchain). With the `elan` toolchain on `PATH`, use the checked-in [`lake-manifest.json`](lake-manifest.json) for the exact Mathlib and inherited dependency revisions. From this `lean` directory, populate the pinned dependencies and their library cache (network access is needed if they have not been downloaded):

```sh
lake exe cache get
lean --version
lean --githash
git -C .lake/packages/mathlib rev-parse HEAD
```

The Lean version is 4.35.0, with Git revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The generated commands check the Lean and all pinned Lake dependency revisions, build the imported stock modules as needed, extract only the selected committed sources into a new temporary source directory, and compile each module with trust level zero (`lean --trust=0`) in dependency order to a separate object directory. They then invoke the distribution’s `leanchecker` for each indexed module, checking compiled declarations in that module. A complete generated replay exits successfully and prints the location of its retained source and object directories; a nonzero exit means a check failed. These are proposed commands to run explicitly, not checks already carried out by the planner. Clean builds can be costly, particularly the large consistency proofs.

Read the generated command sequence before running it. The first command below checks shell syntax only; the second actually runs the checks:

```sh
bash -n /tmp/iu-211-replay.sh
bash /tmp/iu-211-replay.sh
```

Use a separate output path for each invocation. The generated sequence leaves the source and object directories available for examination. An existing replay-group command uses the group's own script and cleanup behavior instead. The planner does not change proof source files or verification evidence. It does not claim byte-identical `.olean` reproduction, recreate an original environment's object hashes, or claim that a freshly compiled endpoint has exactly the same compiler flags or all the auxiliary checks recorded for that package originally. In particular, some original checks disable automatic implicits, treat warnings as errors, or run additional statement and axiom clients; the package-specific instructions and original receipts remain authoritative for those stricter procedures. Follow them when the goal is to reproduce an original full verification rather than recompile the indexed source endpoints.

## Replay inventory

The TSV has one row per numbered result: `result` is the printed number, `status` names the route, `route` is the command or package pointer, `documentation` gives instructions, `detail` explains the selection, `packages` lists source packages, and `endpoints` lists source paths.

- `existing-command`: the planner identified a replay script whose build order contains the selected sources; it prints the existing command.
- `manifest-plan`: the planner has a complete static source-dependency plan and prints generated shell commands. This is not evidence of a new successful replay.
- `documented-package-procedure`: the package has its own instructions; follow those instead of assuming an automatic command exists.

The planner prints an existing command or generates a complete source plan when it can resolve all dependencies; on an unresolved route (including one requiring package-specific instructions) it prints a diagnostic and exits with status 2 rather than a speculative command.

The [source-map JSON](Source-replay-manifests.json) maps a package path (relative to `lean/`) to lists of additional source-order tables or explicit dependency records used to resolve its imports. It is input to the planner, not a verification receipt.

## Other package layouts

Some packages supply their own scripts, composite source maps, split manifests, external provider pins, or exact ordered module lists. Use those instructions rather than substituting a same-name file. For the complete list of package-specific procedures, consult the rows marked `documented-package-procedure` in the [replay inventory](Replay-availability.tsv). Follow the linked procedure for each result; use the other inventory routes when an existing command or complete static source plan is supplied.

If neither the automatic planner nor the package instructions provide a complete route, the original recorded verification still describes what was checked. It is not a substitute for a portable rebuild recipe. The inventory identifies the unresolved mapping rather than presenting a guessed command. A missing mapping in this planner does not establish that the necessary source is absent from the repository: it can instead mean that the separately preserved formats or original provider layout need an explicit adapter.
