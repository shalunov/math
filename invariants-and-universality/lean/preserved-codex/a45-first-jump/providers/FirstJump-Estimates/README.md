# FirstJump.Estimates

Private integration checkpoint for the continuous upper estimates and uniform separation, lines 560–668 of the pinned first-jump proof. The file `pins` identifies the exact proof, audit, monograph, Lean, Mathlib, and three supplied private packages. The source proof and audit were read separately. No copy of them, provider code, binary build directory or private access token is included here.

## What the entry point proves

```lean
import FirstJump.Estimates

open FirstJump
#check Estimates.receive
#print Estimates.Conclusion
#check Estimates.selected_estimates
#check Estimates.estimate_at
#check Estimates.average_at
#check Estimates.sup_bound_at
#check Estimates.separate_uniform
#check Estimates.separate_at
```

* `receive cyl C lev run hC ho hw` takes countably indexed rows with positive conditioning sets, open output cylinders and open successful-step fibers. It uses `Majorants.fair_majorants` to obtain a single closed family before any row assignment or continuous selection. Given a row assignment respecting positive levels and any continuous map of tapes into that family's parameter set, it supplies the actual `Coding.Bounds`, a schedule with `Coding.Good`, and a cone base for the degree equality on every tape. The same schedule satisfies `Conclusion` simultaneously for all strips, outer prefixes, positive levels and selectors. The zero row is immaterial.
* If the family and schedule are already fixed, use `selected_estimates cyl C lev run hC ho hw F r hr sel hs good`. If working directly with `H : Coding.Field`, use `estimates_for` with the lower-semicontinuity, pointwise unit interval and vertexwise almost-everywhere bounds for the event probabilities. These properties of the actual selected rows are proved in `selected_bounds`. No separation or uniform convergence is assumed.
* The strip is `Scalar.strip l`, with `3 ≤ l`. A prefix is `p : Fin k → Bool`, including the empty prefix. The outer expectation is the integral on the literal monograph `bitCylinder p` divided by its fair mass. `prefixPair_pos` and `prefixPair_mass` establish positivity and the change of variables to independent tapes. `Selector` is countable and contains the output length, the read length and an arbitrary finite table with optional strings. `Selector.read` sees only the first tape of the split. `Selector.chosen` and `Selector.blank` give the two formulas for the average.
* `estimate_at` proves uniform convergence of the finite means built from `Coding.vd` on the entire tape × strip, continuity of `upper`, and the lower bound for the nested conditional expectation at `Coding.v`. The limit depends only on the original data, without any threshold or strip in its definition. `finite_continuous`, `upper_continuous` and `coded_representatives` give separate finite, limit and version statements.
* For distinct scalar values, `average_at` bounds the integrated absolute selector average by `Scalar.A w z` times the L¹ norm. `sup_bound_at` bounds the supremum over **all** matching selectors by `A / μ(P) · (M_D · 2⁻ⁿ + 2 · 2⁻ᴰ)` for every positive level and every starting depth. Here `M_D` counts the parent vertices in the supplied schedule. `separate_uniform` places both the input and the selector after the eventual level quantifier. `separate_at` gives convergence to zero of the actual supremum. The outer prefix and pair of distinct scalar values are fixed throughout a separation limit.

## Two points in the proof

The selector law is a scaled restriction on the pair of independent tapes `(r,u)`. The unused tape `t` is integrated first for each signed difference. In `coding_history`, `Coding.conditioned` is applied to the signed increment with fixed input and first tape, after the outer prefix has settled. `Lists.History.bound` and `raw_step` take the absolute value after that averaging. The marginal cost includes the selector length. For matching selectors `Selector.joint` uses the joint density and `cancel_prefix` integrates out the fair prefix to remove that factor. `raw_drop` removes the outer restriction at finite depth before the unrestricted telescoping estimate.

At each depth only finitely many vertices occur. `Stage.ae` transfers the exceptional sets using absolute continuity. `lower` intersects the conull statements over the countably many stages. It uses lower semicontinuity of the actual selected event probabilities at the limit and `fatou_lower`, proved by dominated convergence of minima. There is no evaluation of an almost-everywhere majorization at a moving limiting parameter.

## Compatibility

The unmodified packages built separately and matched `upstream.sha256`. Their joint import exposed a conflict between the monograph's `IUPrintedFiniteSupport871` and `Mathlib.Data.PFun` over `PFun` and its notation. This comes through three vendor files importing the complete Mathlib umbrella. Import order cannot give these declarations two meanings.

`providers.sh` preserves the original source directories and creates temporary copies in `$UPSTREAM/source`. Only the single umbrella import in each of `Gametheory.Simplex`, `Gametheory.Scarf` and `Gametheory.PathComponents` is replaced with the six explicit imports in `Brouwer.imports`. All proof bodies and all original FirstJump sources remain intact. The supplied Brouwer MIT license is copied alongside the staged files. The exact checksums are in `staged.sha256`. The rebuilt objects are pinned by `compatible.sha256`. Six vendor objects and six dependent Majorants objects have different hashes. Coding, Scalar and the other four Majorants objects match the original hashes. `check-provider.sh` checks the original 25 core and four Coding-adapter signature and axiom receipts byte for byte.

Use the compatible build throughout any combined client that also imports the monograph computability modules. Build the other FirstJump packages into one object tree alongside these modules. The original broad Mathlib import will reintroduce the conflict.

## Reproduction

Use the pinned Linux x86-64 Lean distribution with its bundled checkers. Supply the Mathlib object directories and dependencies on `LEAN_PATH`. Follow the original Scalar package's public provider steps at the specified A.4.3 pin. Its public build contains 108 modules and 132 auxiliary files checked by `public.sha256`. The separate `public-sources.sha256` records the inputs relative to the provider checkout with the `stock` and `RR` directories. The public closure is reused unchanged.

Set `CODING_SRC`, `SCALAR_SRC` and `MAJORANTS_SRC` to the absolute extracted roots of the three verified private archives. Each root must contain its own `SHA256SUMS`. Set `PUBLIC` to the absolute public provider build directory. Choose a fresh `UPSTREAM` directory separate from the source and the local output. The optional `REUSE_ORIGINAL` may name a directory of original objects matching `upstream.sha256` to reuse Coding and Scalar. Use Bash with GNU coreutils, sed and Python 3.

```sh
sha256sum --quiet -c SHA256SUMS
export UPSTREAM="$PWD/build/providers"
export OUT="$PWD/build/client"
bash providers.sh
bash check-provider.sh
bash replay.sh
```

The replay script also accepts `build`, `kernel` and `external` separately, in that order. It verifies the public and compatible object manifests, checks the 17 proof modules with warnings as errors, then runs the independent client `EstimatesCheck.lean`. The `targets` file lists 48 named results. `leanchecker` checks the receiving modules. The standalone `EstimatesAtlas.lean`, adapted from the preserved A.4.3 checker, replays the closure of the roots and all local theorems in an empty Lean kernel and compares every type. The independent export route applies `leanchecker --from-export`, Nanoda and Lean4Lean to the named proof closure. The raw export is regenerated locally and its digest is retained. See `receipts/` for the matching logs, signatures, local dependency table, object hashes and exported theorem records. The checker programs are outside the proof imports.

## Boundary

This is an external Lean theorem on the monograph's actual tapes, fair measure and degree relation. It does not construct the shifted simulator, continuous cofinal selection or later recovery. It supplies no interpretation in the internal `IU823FO.Model` and proves no full Martin II result. No additional invariance, monotonicity, determinacy or choice rule on degree maps is used by this analytic component. No public release has been made.
