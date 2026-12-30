# Recompiling an indexed proof from public sources

Begin with the [numbered-result proof index](Recent-coverage.md). The final column records the original verification and, for many results, an existing replay command. Read the linked package documentation before running a package-specific command. The different proof packages are not interchangeable: some intentionally retain different sources with the same Lean module name. Do not mix their object directories.

## One-result source plan

The script [`source-replay-plan.py`](source-replay-plan.py) is a **static command generator**, not a proof checker. Run it from `invariants-and-universality/lean` after checking out the repository:

```sh
python3 source-replay-plan.py 2.1.1 > /tmp/iu-211-replay.sh
```

If the indexed result already has a replay command, or the exact indexed source paths are all in an existing replay group's build order, the script prints that command. Otherwise it tries to construct a source-only dependency plan for every indexed Lean endpoint using recorded package manifests, exact public provider identities, and literal source imports. Where an import is not listed in these manifests, a uniquely identified module under that same package may be used at the selected committed revision; this does not reconstruct a missing historical object pin. It refuses to emit a complete command sequence when a project import has no unambiguous source mapping. Where a package uses special setup or staged library providers, follow its linked original procedure in the inventory instead. The separate [`Replay-availability.tsv`](Replay-availability.tsv) records the outcome of the static inventory at the audited public revision, including the first unresolved mapping for each endpoint. A partial plan is not a complete result replay. Package-specific recipes may cover results for which the automatic planner has no complete mapping.

Use `--json` to examine the selected module names, exact repository paths, Git blob identities, and originating source manifests, or `--inventory` for all numbered results. `--revision COMMIT` selects a particular commit in the local Git repository, defaulting to `HEAD`; `--repo PATH` specifies the repository root. The planner uses only committed Git objects. The companion [source-map adapters](Source-replay-manifests.json) name additional original public manifests and explicit source pins for particular package layouts; an alternate adapter map can be supplied using `--mapping PATH`. A selected dependency that deliberately replaces a stock-library module is not silently treated as stock; use the original package-specific source-order procedure instead. It does not read compiled objects, invoke Lean or Lake, run a package script, or download anything. Its source plans are checked for dependency order and ambiguous module versions, using the source imports, not the original compiled-object cache.

## Prepare stock Lean and Mathlib

Install the toolchain specified in [`lean-toolchain`](lean-toolchain). With the `elan` toolchain on `PATH`, use the checked-in [`lake-manifest.json`](lake-manifest.json) for the exact Mathlib and inherited dependency revisions. From this `lean` directory, populate the pinned dependencies and their library cache (network access is needed if they have not been downloaded):

```sh
lake exe cache get
lean --version
lean --githash
git -C .lake/packages/mathlib rev-parse HEAD
```

The Lean version is 4.35.0, with Git revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The generated commands check the Lean and all pinned Lake dependency revisions, build the imported stock modules as needed, extract only the selected committed sources into a new temporary source directory, and compile each module with trust level zero in dependency order to a separate object directory. They then invoke the stock named `leanchecker` on each indexed endpoint. These are proposed commands to run explicitly, not checks already carried out by the planner. Clean builds can be costly, particularly the large consistency proofs.

Inspect the generated command sequence before running it:

```sh
bash -n /tmp/iu-211-replay.sh
bash /tmp/iu-211-replay.sh
```

Use a separate output path for each invocation. The generated sequence leaves the source and object directories available for examination. An existing replay-group command uses the group's own script and cleanup behavior instead. The planner does not change proof source files or verification evidence. It does not claim byte-identical `.olean` reproduction, recreate an original environment's object hashes, or claim that a freshly compiled endpoint has exactly the same compiler flags or all the auxiliary audits of the producer's original run. In particular, some original checks disable automatic implicits, treat warnings as errors, or run additional statement and axiom clients; the package-specific instructions and original receipts remain authoritative for those stricter procedures. Follow them when the goal is to reproduce an original full verification rather than recompile the indexed source endpoints.

## Other package layouts

Some packages supply their own scripts, composite source maps, split manifests, external provider pins, or exact ordered module lists. Use those instructions rather than substituting a same-name file. Examples of distinct documented layouts:

- [A.4.3](preserved-codex/a43-relative-randomness/README.md): checks the source inventory; an isolated pinned dependency layout and `JOBS=2 ./replay.sh all` run the producer's source/verification procedures.
- [A.4.4](preserved-codex/a44-perfect-fiber-joins/README.md): separate dependency directories, pinned public repository sources (including the Kjos-Hanssen repository) and documented staging, followed by `bash pfj/build.sh` and the package's verification procedures.
- [A.4.5](preserved-codex/a45-first-jump/README.md): separate source and model-verification scripts; follow the listed checks and prerequisites in order, not a single arbitrary co-import.
- [§8.4.4](preserved-codex/844-internal/README.md): supply the exact Mathlib checkout, absolute stock library paths, and the immutable §8.4.2 donor directory to `replay.sh`.
- [§9.3.1](preserved-codex/931/README.md): materialize public providers at the listed locations, set `MATHLIB_LEAN_PATH`, then run `verify.py` and `audit-run.py` as documented.
- [Transport endpoint groups](transport-endpoints/README.md): separate `measurable-tests` and `one-target` replay commands, including their precise public-provider overlays and optional warm mode.
- [§13.B.1](preserved-codex/13b1-positive-borel/README.md) and [§13.B.2](preserved-codex/13b2-positive-borel/README.md): especially large proof closures. The source order and named/fresh kernel verification procedure are documented in the original packages; do not interpret the recorded incremental source checks as a full cold rebuild. The sources, commands, and receipts are separate.

If neither the automatic planner nor the package instructions provide a complete route, the original recorded verification still describes what was checked. It is not a substitute for a portable rebuild recipe. The inventory identifies the unresolved mapping rather than presenting a guessed command. A missing mapping in this planner does not establish that the necessary source is absent from the repository: it can instead mean that the separately preserved formats or original provider layout need an explicit adapter.
