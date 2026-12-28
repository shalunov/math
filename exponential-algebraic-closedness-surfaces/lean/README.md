# Exponential-algebraic closedness over additive curves and surfaces

The project builds two declarations about the graph of coordinatewise complex exponentiation in arbitrary positive ambient dimension.

- [Theorem 1(i)](EACSurfaceExistence16.lean), `EAC.surface_exponential_algebraic_closedness : EAC.ExistenceTarget`, gives an exponential point when the additive projection has dimension at most two.
- [The curve clause of Theorem 1(ii)](EACCurveDensity.lean), `EAC.curve_exponential_points_zariski_dense : EAC.CurveTarget`, gives Zariski density of the exponential pairs when the additive projection has dimension one. The same module exports `EAC.curve_exponential_point_outside_closed` for any proper closed subset of the paired variety.

Both use the [original definitions](Solution.lean) of a closed irreducible free rotund variety, paired integer-matrix projections, algebraic dimension, and the exponential graph.

## Build from source

From the repository root, with Git and [elan](https://github.com/leanprover/elan):

```sh
cd exponential-algebraic-closedness-surfaces/lean
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build
```

Use this project directory, not the repository root: its [toolchain](lean-toolchain) pins Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Its [manifest](lake-manifest.json) pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies. No `lake update` is needed. The unqualified cache command downloads the entire Mathlib cache; allow substantial disk space. No third-party checkout, binary proof object or cache is committed here.

The [source manifest](verification/EACSurfaceExistence16.sources.sha256) covers the 2,628 project modules reachable from the existence theorem. Verify their bytes on Linux with `sha256sum -c verification/EACSurfaceExistence16.sources.sha256` from this directory. [The original stock Lean axiom report](verification/EACSurfaceExistence16-stock.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. An [independent stock Lean replay](verification/replay43/receipt.json) checked 101,057 reachable declarations from 4,910 owner modules in a fresh kernel at trust level zero, with precisely these three axioms. [Replay transcript](verification/replay43/EACIndependentReplay43-result.log) · [checker source](verification/replay43/EACIndependentReplay43.lean).

After building the existence theorem, run its original replay from this directory.

```sh
bash verification/replay43/EACIndependentReplay43.sh
```

The script reads Lake’s compiled-module search path without invoking `lake env` with a child process. This avoids Linux’s per-variable limit when Lake’s source search path is large.

The recorded run checked the original compiled bodies; it does not certify a fresh source build from this checkout or constitute a Palomar hosted verdict.

## Curve-density proof and replay

For a polynomial `f` on the full pair that is nonzero somewhere on the variety, the [reduction](CurveDensityFromExistence.lean) adjoins one coordinate pair `(t,v)` satisfying `v = t f(x,y)`. The torus condition on `v` forces the projection to avoid the zero set of `f`. Over this principal open, `t` ranges over all nonzero complex numbers. For an independent row system using the new column, integer row operations leave one additive pivot varying with `t`, and old rows retain their dimension on the open. This proves rotundity of the lift. Among three distinct additive coordinates of the lift, at least two come from the original curve, so Theorem 1(i) applies. Projecting its exponential point gives the desired exponential pair.

After the default build, run the [statement and axiom checks](verification/curve-density/Check.lean) and [fresh stock-kernel replay](verification/curve-density/Replay.lean) from this directory.

```sh
lake env lean verification/curve-density/Check.lean
bash verification/curve-density/replay.sh endpoint
```

The replay checks both curve declarations in an initially empty kernel at trust level zero. It checks that the density declaration has type `EAC.CurveTarget` and that the existing existence theorem occurs among the dependencies. [Endpoint replay log](verification/curve-density/endpoint-replay.log) · [Endpoint axiom report](verification/curve-density/endpoint-axioms.txt) · [Reduction replay log](verification/curve-density/reduction-replay.log).

## Historical checkpoint

The earlier [conditional theorem](Frontier13.lean), [audit output](verification/axioms13.log) and `bash replay.sh` are preserved. That script builds and audits Pass 13. The AI-assisted final development builds on these sources in place, without a second copy.
