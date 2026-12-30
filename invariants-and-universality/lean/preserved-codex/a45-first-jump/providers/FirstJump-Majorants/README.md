# FirstJump.Majorants

Private integration checkpoint for the analytic majorant lemma, lines 371–434 of the 30 December first-jump manuscript. No public release has been made.

## Entry points

Import `FirstJump.Majorants`. The exact elaborated signatures and axiom reports are in `evidence/Signatures.txt`. The names below use the namespace `FirstJump.Majorants`.

* `Cube` abbreviates `ℕ → Set.Icc (0 : ℝ) 1`, definitionally the point type in `RR.Cube`.
* `major ν cap B hlsc hb hm` returns `Nonempty (Family ν cap B)`. The arguments of `B` are a countable row index and a pair `((b,p),w)`. The hypotheses require joint lower semicontinuity per row, values in the closed unit interval, and a mass bound at each parameter. The base is compact metrizable. The sample space is compact, second countable, metrizable, totally disconnected and Borel. Use `major_with` to fix a particular injection from row–clopen pairs to the natural numbers.
* `major_event` starts from a family of joint open sets with a measure cap on each target-tape section. The nesting is `(((b,p),(m,u)),s)`. Its section probabilities integrate out `s` under `ProbabilityTheory.cond μ (C i)`. The lemmas `section_mass` and `section_prod_mass` give the two integral bounds.
* `tape_majorants μ cyl C level run hC ho hw` implements the clipped construction for ordinary tapes `ℕ → Bool`. Supply the monograph's `InvariantsUniversality.JPCube.fairHaar` as `μ`. A row index may encode the triple of program, conditioning cylinder and level. Its clipping cap is `(2 : ℝ)⁻¹ ^ level i`. The conditioning cylinders must have nonzero measure. The cylinder interpreter `cyl : D → Set (ℕ → Bool)` has open values. The output `run i k ((b,p),m,s) : Option D` is a single proposed cylinder at a time. A missing proposal blocks this history permanently. A witnessed empty proposal handles idle stages. A successful output's fiber must be open, as supplied by strict evidence for the finitely many comparisons queried by that step. No openness of the blocked fibers is needed.
* `Trim.row_eq_raw`, `event_eq` and `trimmedB_eq` give agreement on successful runs. The caller identifies the raw union of the proposals with the original program row. That simulation belongs to the shifted-name interface. The present package does not duplicate those names or assume the majorant conclusion at that interface.

## Returned family

Choose `F` from the returned nonempty type. Its closed set `F.L` has a nonempty section `F.sections b` over every base. Each `F.H i z` for `z : F.L` is a class in `MeasureTheory.Lp ℝ 2 ν`, with the pair law `ν = μ.prod μ` in the tape application. The proof of `F.weak i g` gives continuity of the inner product with every test vector. The bounds are `F.unit`, `F.norm₂`, `F.norm₁` and `F.dominates`. The last of these is an almost-everywhere assertion for each chosen parameter. It gives no guarantee at a particular exceptional pair.

The coordinates record every clopen mean. They include all interleaved tape cylinders and the root. The multiplied identity in `F.means` remains meaningful on null clopens. Positive-measure sets have the claimed normalized means. See `F.root`, `F.children` and `F.lower` for the root budget, equal-child identity and lower constraints. Given a continuous injective tape coding, `F.prefix_martingale`, `F.prefix_tendsto` and `F.prefix_limsup` identify the coordinate process and its limit. For the monograph's pair coding, the intended arguments are `MissingMass.join_continuous` and injectivity from `MissingMass.split_join`.

## Proof organization

The finite problems use the two-vertex simplex for each interval. Nested compact intersections give the countable cube fixed point. The approximations use the complement's thickened indicator on the strict subgraph. One increasing sequence works across all clopens of a given row.

For the passage to a limit the formalization keeps an additional weak unit ball per row. Weak compactness follows from Banach–Alaoglu and the real Riesz isometry. The closed constraints include the common clopen moments and comparisons of integrals on measurable sets. At each approximate fixed point the approximating functions themselves give the ball witnesses. Intersecting the nested compact sets, then projecting away the witnesses, yields the closed parameter set. Set-integral comparison gives the almost-everywhere inequalities. A π-system argument shows that the clopen moments separate vectors. Compactness then makes the inverse on the image continuous. This proves weak continuity directly. The prefix martingale and limsup identification are proved separately using Mathlib's convergence theorem.

## Pinned inputs

| Input | Revision |
| --- | --- |
| Lean | `v4.35.0` / `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer/tree/0733484a2d5abc562d22dadd403e8a9006730448) | `0733484a2d5abc562d22dadd403e8a9006730448`, six unmodified source modules with upstream MIT license |
| Monograph compatibility reference | `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`, preserved A.4.3 |
| Private proof and audit | `original manuscript checkpoint` at `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, `martin/first-successor/2026-12-30/` |

The TeX source has Git blob `0a43cc1cb8729a54ce6a7c5ed9070943f2b7d4d8` and SHA-256 `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. The audit has Git blob `8a2633e28726ddeb95d3c7e2da7eea940192f68e` and SHA-256 `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`. These files were read separately. The archive contains no copy of them. The analytic proof has no dependency on a degree-theoretic hypothesis, the A.4.3 theorem or a determinacy axiom. Those belong to other steps of the larger proof.

## Reproduction

Use Bash on Linux x86-64 with curl, zstd, tar, Python 3, git and GNU coreutils. For a clean run choose an empty dependency directory. The optional bootstrap downloads public pinned dependencies and Mathlib's binary cache. It does not contact the private proof repository.

```sh
export FJM_DEPS="$PWD/../majorants-deps"
bash bootstrap.sh
bash replay.sh
```

An existing dependency directory can be used directly if it contains `lean-4.35.0-linux/bin/` and `mathlib/.lake/build/lib/lean/` with the pinned package objects. To inspect a specific result after building, use `source env.sh` and run Lean from this project's root. The modules never write into the monograph tree.

`build.sh` checks the source manifest, builds the vendored modules, then compiles all nine core modules with warnings treated as errors. `check.sh signatures` checks the exported names and their axiom dependencies. `check.sh named` replays the nine project modules and six provider modules in Lean's kernel. `check.sh independent` exports the transitive closure of all names in `targets` and replays it with Lean, Nanoda and Lean4Lean. The export is regenerated locally. The name, type and proof expression IDs for each of the 25 roots are in `evidence/Roots.tsv`. The inspection script checks the three expected axioms directly in this export. Its digest is in `evidence/Terms.sha256`. The raw build-specific object hashes are in `evidence/Objects.sha256`.

The analytic proof is complete for its stated inputs. The shifted simulation, the continuous cofinal selection, the interpretation over the internal model and the complete first-jump argument remain outside this checkpoint.

## Checked interface to Coding

The optional tenth module is `FirstJump.Majorants.Coding`. It imports the entry point above and the exact `FirstJump.Coding.Schedule` module of the private Coding archive. The latter defines `Coding.Field` and proves `Coding.schedule_exists`. Its predecessor `FirstJump.Coding.Analytic` defines `Coding.Bounds`. The archive has 36,732 bytes and SHA-256 `e3877cb1a4ec2202be0f927b763f0fd7a4c93c0198549a34923c6a1bfff7b6ef`. The three required Coding objects and `JPCube` were built from the supplied sources. Their hashes matched the upstream receipts. No source from that archive is duplicated here.

* `fair_majorants` specializes the clipping and construction to `InvariantsUniversality.JPCube.fairHaar`, then supplies the exact `Coding.Bounds` and a `Coding.Good` schedule for every continuous choice into the resulting closed set and every row assignment respecting positive levels.
* `F.codingField row sel : FirstJump.Coding.Field` is definitionally `fun n x => F.H (row n) (sel x)`. Use `F.codingBounds row sel hr hs` for the bounds and `F.codingSchedule row sel hr hs` for the schedule. Here `hr : ∀ n, 1 ≤ n → level (row n) = n` and `hs : Continuous sel`. The row at zero can be arbitrary. The proof of `F.codingDominates` keeps the almost-everywhere lower inequality after this restriction.
* The adapter calls the supplied schedule proof directly. Its output bounds have the argument type of `FirstJump.Coding.coding` in the full Coding package. The subsequent degree and conditioning modules were not rebuilt for this interface check. No convention for implementing the selection is assumed.

After building the core and obtaining the original private Coding archive separately, set `FJM_CODING_ARCHIVE` to its absolute path and `FJM_JPCUBE` to the absolute path of `invariants-and-universality/lean/marked/JPCube.lean` from the pinned monograph. Run `bash coding-check.sh`. This uses the four source dependencies needed by the interface. Its outputs are confined to `.coding/` and `build/receipt/`. The script compares object hashes, exact signatures, named replay, four theorem records and an independent Nanoda replay against `evidence/Coding*`. To use these local builds together, source `env.sh` in the project root and prepend `$PWD/.coding/build` to `LEAN_PATH`.
