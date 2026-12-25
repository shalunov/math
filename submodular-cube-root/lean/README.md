# Cube-root approximation and learning of monotone submodular functions

This is a standalone Lean formalization for [the pinned paper](https://github.com/shalunov/math/blob/0203c4bdf5d21fbee8356132db892eeb83cf0347/submodular-cube-root/cube-root-learning.tex). The [TeX published with the paper](../cube-root-learning.tex) has Git blob `395ec5e941b87bc9518e587fc37d7efeff5bd74b`. The compiler is Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## What the checker proves

The main file is [Results.lean](Results.lean). All names below are in `CubeRoot` unless qualified. [CubeRootTargets.lean](CubeRootTargets.lean) retains the three supplied draft propositions verbatim. [CubeRootModel.lean](CubeRootModel.lean) supplies their definitions.

| Paper | Checked result | Scope |
| --- | --- | --- |
| Theorem 1, line 39 and §§1–4 | [`allSets : theorem1`](CoverageExact.lean) | For every normalized monotone submodular target on an n-element ground set, n ≥ 1, a single nonnegative coverage vector satisfies f ≤ h ≤ 9 n^(1/3) f on all subsets. |
| Theorem 2, line 43 and §§5–8 | [`real_fit`, `rat_fit`](ListFit.lean) and [`finite_fitting`](Results.lean) | Fixed algorithms take only n and a list of labeled examples. Every emitted weight is nonnegative. Every consistent input row satisfies f ≤ h ≤ 81 k f, including zero labels, where k = ⌈n^(1/3)⌉. The time bounds use the indexed arithmetic schedules below. |
| Theorem 2, §§9–11 | [`sampleOrder`, `generalization`](Generalization.lean), [`pmac_real`, `pmac_rat`, `learning : theorem2Indexed`](Results.lean) | With probability ≥ 1−η over m IID rows, the fresh draw satisfies g ≤ f ≤ 121 k g with probability ≥ 1−ε under the same arbitrary law. The returned g is h/(99 k). Both ε and η range over (0,1). |
| Theorem 3, line 45 and §§12–13 | [`lowerBounds : theorem3`](LowerExact.lean) | Three eventual lower bounds at c (n/log n)^(1/3) for matroid ranks. The constants and thresholds for sketches and learners can depend on the given polynomial. The learner may assign any probability measure to each observed sample. |

**Boundary of the result.** The exact checked conjunction is `indexed_results : theorem1 ∧ theorem2Indexed ∧ theorem3`. The printed paper specifies arithmetic and bit complexity. The draft additionally chooses a particular stack instruction set. This project proves polynomial bounds for the explicit indexed schedules. It does **not** prove `CubeRoot.theorem2` in the stack representation. The first missing bridge is a simulation of the indexed storage and control by a fixed list of `Machine.Instr` with polynomial overhead. The stack claim would also require its field and binary instruction implementations, stream processing and halting proof. The checked types of `Run.realProgram` and `Run.bitProgram` describe functions returning the encoded output and an operation count. No such simulation is postulated. The separate theorem `theorem2_of_polyFit` is conditional and is not used for `indexed_results`.

## Crosswalk and proof choices

* A subset is a `Finset (Fin n)`. The target predicates are exactly normalization, monotonicity and submodularity. `cover_eq` identifies the disjointness conditional with a weighted hit sum. [Solution/Coverage.lean](Solution/Coverage.lean) proves `Cube.Target.greedy`, `Cube.Dom.layers`, `Cube.Dom.soft_test`, `Cube.dual_parameters`, `Cube.hitting_bound`, `Cube.farkas` and `Cube.all_sets`. Finite threshold subdivision and maximization of a residual budget replace Poisson clocks. The parameter argument covers zero dual cost as well.
* In [Solution/Algorithm.lean](Solution/Algorithm.lean), `Cube.Fit.feasible_margin` proves feasibility for the robust rounded data. The scale LP retains the v/8 lower bound and drift budget 2. `Cube.Fit.separate_spec` verifies the hitting tests including conditional-expectation rounding. [Solution/Bounded.lean](Solution/Bounded.lean) implements the separator via a bounded search with rational repair. The algorithm uses `Cube.Fit.Norm.compute_lp`, `Cube.Fit.Norm.oracle_spec` and `Cube.Fit.Project.recover`. The internal thresholds are 78 k for separation and 79 k for recovery. Two projected iterations replace a general LP solver and ellipsoid recovery. The existential extension of the input labels is used in correctness proofs only.
* The trainers group and round using comparisons, remove zero rows and earlier groups from later masks, and rescale and concatenate the emitted terms. The input list can be empty. For rational data the target still takes real values away from observed sets. The PMAC proof only asks for representable labels on the support. `iidMean` sums the product of the m draw probabilities times the integrand. The inner `prob` sums the mass of the test event without conditioning on the observations.
* The repetition count a is the least odd integer ≥ 1000 log(200/ε). The sample threshold is the ceiling of (20/ε)(2 n a log(200 e a/ε) + log(2/η)). The bound holds for every m at least that threshold. `sampleOrder` uses constant 3,000,000,000 multiplying (n log²(2/ε) + log(1/η))/ε. The clocks and sample formula play no role in fitting the supplied data.
* [Rates.lean](Rates.lean) derives the asymptotic quantifiers from the actual Mathlib matroids of [Solution/Parameters.lean](Solution/Parameters.lean). For D ≥ 5 and n ≥ (100000 D)² the finite obstruction is (n/(2097152 D log n))^(1/3). Coverage uses D = 5 and allows all real nonnegative weights. The sketch proof uses all binary lists of length at most the budget and an arbitrary decoder. An extra length coordinate distinguishes strings with identical padding. The other two bounds allow D = d + 5 for a budget ≤ C(n+1)^d.
* [Randomized.lean](Randomized.lean) proves measurability of the failure event. Conditioning on observed labeled tuples and integrating over hypotheses extends the counting bound to arbitrary output laws, including measures with infinite support. The uniform law on the distinct constructed sets precedes the choice of sample count and learner. The target may depend on the learner and is fixed before sampling. Error strictly greater than 1/4 occurs with probability at least 1/8. Neither training nor decoding time is restricted in the lower bounds.

## Computing and accounting

[RunBlock.lean](RunBlock.lean) runs the inner projected search and the outer update while accumulating counts. `loop_spec` relates every prefix to the certified deficits and their sum of charges. [RunSample.lean](RunSample.lean) processes the actual sorted keys once, combines the lists and totals the costs. `execute_cast` proves equality of the ordered outputs after embedding **and** of the counters. Both modes execute the normalized rational subproblems. Original real labels enter through arithmetic and comparisons.

[Encoding.lean](Encoding.lean) and [BinaryIO.lean](BinaryIO.lean) prove round trips for the sample and output streams, bit validity and length bounds. The binary implementation has type `List Bool → List Bool × ℕ`. It reads n in unary and then n membership bits per row, a sign and two self-delimiting binary naturals. The real version uses one exact scalar per label. [Cost.lean](Cost.lean) proves a single C and d per model bound the charge of training plus one prediction on **every** input sample. These cost bounds need no target promise. The real bound is C(n + m + 1)^d and the binary bound is C(b + 1)^d where b is the actual full input length.

The cost convention is the indexed arithmetic model described in [IndexedModel.md](IndexedModel.md). Table comprehensions are materialized once, finite sums denote scans and masks are stored by index. The schedule pads front-end work to `prepMax`, skipped cut requests to the full update, and I/O to 16 register slots per cell plus a fixed 16. The charge for a bit-mode slot uses `Words.cost` at twice the reserved magnitude width. This includes signed arithmetic, comparison, quotient and remainder at quadratic bit price, plus the bounded Euclidean loop for reduction. `Rational.Widths` and `AllBlocks` retain the register and loop certificates. The width and operation schedules are explicit polynomials. These charges describe that data layout and those primitive prices. They give no wall-clock estimate for Lean evaluation of higher-order functions or a circuit-level verification of the integer operations. The polynomial bounds are very large.

## Source and reproducibility

The earlier saved archive `SubmodularCubeRoot-Pass2.zip` has SHA-256 `20f36c0002b5169b170a78120d3eca1a4e77e5f662bf5d52f2f0675cf38847f5`. Its 36 proof modules, including the root `Solution.lean`, are preserved byte for byte. The source was taken directly from the archive. All verification records here were generated anew. [checks/changed.txt](checks/changed.txt) lists the individual sources, their digests and the import-only change to the companion model. [compare.py](compare.py) repeats that check given the original archive and the two original draft files.

In a fresh checkout with the pinned Lean compiler, Python 3 and Git, run the following from this directory. The first two commands supply the identical paper source expected by the original verifier without committing a second copy of the paper.

```sh
mkdir -p source
cp ../cube-root-learning.tex source/cube-root-learning.tex
sha256sum -c source.sha256
lake exe cache get
python3 verify.py
```

For an existing clean Mathlib checkout at the pinned revision with its built dependencies in `.lake/packages`, use `python3 verify.py /absolute/path/to/mathlib4` instead. The script creates a new `verify-*` directory and uses that directory plus the pinned dependencies on its Lean search path. It checks the TeX blob and compiler and dependency commits, verifies all Lean file digests, compiles each source with stock `lean -t0`, checks the axiom reports and runs `leanchecker --fresh --verbose Results` with one thread. The fresh replay starts with an empty kernel environment and includes the transitive imports. The audit is a separate source containing inspection commands. No compiled project files are needed to start.

[Build](checks/build.txt) · [Toolchain and revisions](checks/pins.txt) · [Compiled sources](checks/compiled.sha256) · [Types and definitions](checks/Audit.log) · [Axioms](checks/axioms.txt) · [Fresh kernel replay](checks/fresh.log)


## Additional checks

[tools/Dependencies.lean](tools/Dependencies.lean) traverses constant references in the compiled project modules. The [trace](checks/trace.log) checks the paths for both fitters, the two costed programs and all three results. Run `sh tools/trace.sh /absolute/path/to/verify-directory` using the clean build directory printed by the verifier. The graph checker adapts the earlier archive's dependency utility to the new roots.

[tools/Example.lean](tools/Example.lean) exercises the binary encoder and decoder on a list containing repeated positive fractional labels and a zero. It also executes the binary trainer on an all-zero sample and an empty one. [Example output](checks/example.log) is a smoke test only. The universal statements are verified by proofs.

The archive includes the 51 checked Lean source files in the project root and `Solution/`, the two separate verification utilities in `tools/`, and all check records. The build uses no project-specific plugin or compiled proof binary. The [Lake build](checks/lake.log) passed and suggested adding `module` headers to imports of modular Mathlib files. The source retains the older module style to preserve the existing proof files.

[Stock per-module replay](checks/module-replay.log) uses `leanchecker --verbose` separately for each file with definitions or inspection commands, with one thread. The import-only alias `Solution.lean` is compiled by `verify.py` and contributes no declarations. The independent fresh replay uses the full `Results` import closure.

## Recorded outcome

All 51 project and audit files passed the clean trust-zero build. The verifier accepted 67 axiom reports. Sixty-five listed only `propext`, `Classical.choice` and `Quot.sound`. The two polynomial certificates listed only `propext`. The 50 separate replays from imports succeeded. The stock fresh kernel replay of `Results` exited 0 in 444.39 seconds.

## Public source distribution

All 53 Lean files (51 project/audit files and two stand-alone inspection utilities) are byte-identical to the checked archive, as are the dependency lock and executable verification recipes. The [original archive manifest](checks/original-archive.sha256) records SHA-256 digests before publication. The public receipts replace only the original workspace build-directory and compiler-bin prefixes with placeholders; the commands, reported outcomes, and timings are otherwise unchanged. The fresh replay and axiom reports are unaltered. The TeX is published once in the parent directory, not copied into this package.
