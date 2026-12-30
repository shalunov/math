# Internal first-jump estimates

Private source checkpoint for integration review. The package uses Lean 4.35.0 and the pinned A.4.3 monograph. Every depth, strip, price, stage, table and prefix length is an element of `IU823FO.N M`. The result applies to arbitrary `IU823FO.Model`. The direct receiver has two inputs, `ad : AD M` and the original `h : FirstJump.Internal.Shifted.Selection F E d f β C τ μ`.

## Integration

```lean
import FirstJump.Internal.Estimates
```

Use the following line inside the recovery proof.

```lean
obtain ⟨K,dg,op,lower,out,sep⟩ := FirstJump.Internal.Estimates.for_receiver ad h
```

The last five arguments of `FirstJump.EstimateReceiver.recover` are then `dg op lower out sep`. The original grid is `L2.grid (tables C) (chartRow d)`. The event is `L2.selected_event β C d`, the prefix sample is `IU8114.sample (hi d)` and its length is `lo (hi d)`. The adapter uses test n at chart row S n with the original plan. `coded_receiver` gives the actual single `RecoveryInternal.CutTable` tape in addition. The standalone client `ReceiverCheck.lean` applies the three results to the lead's actual `EstimateReceiver.to_cuts`. Its statement quantifies over every random reference point and outer cylinder.

## Argument

The direct proof uses a refinement of the estimates argument adapted to the recovery interface. Only the quarter threshold is queried there. A key is enabled at that threshold when some scalar neighbourhood certifies the desired thinness at all base inputs on the strip. Dropping the nonnegative outer prefix restriction and paying for its length allows this uniformity. A scalar outside the closed strip has an empty relative neighbourhood.

* `Decode` translates the recovery encoding of a tagged table, including blanks and noncanonical entries. A genuine pointwise match implies the a.e. match used in the integration proof.
* `Direct`, `GridPrice` and `WordGrid` work with the actual grid at a common precision for an entire finite interval of depths. Definable finite bounding obtains that precision inside M. `late_prefix` and `early_prefix` identify the signed conditional sums before taking the absolute error. The determinant depth is fixed throughout a neighbourhood. Joint integration cancels the selector's prefix factor. The starting depth and the resulting level bound are independent of all table and selector sizes.
* `Claims`, `Plane`, `Charge`, `Paid` and `Truth` compare finite seed trials to the Majorants grid, use its one-unit rounding allowance and account for the bad decoder cells. `four_lanes` uses the actual finite lottery and counts independent prefixes, including all padding multiplicities. Every true event persists at the finite vertices eventually. The definable Fatou argument `true_price` transfers the price to the actual limiting vertex. This route avoids evaluating a representative on a null diagonal.
* `Permute`, `Restrict`, `Scatter` and `Repack` turn four independent RR lanes into the required nested interleaving. They remove the prescribed seed prefix via the actual free tail. The argument uses internal clopen counts and compactness, including unrestricted other lane bits.
* `Gate`, `Cover` and `Receiver` use the genuine selected event on the prescribed prefix and prove the exact `Lower`, `Exterior` and `Separation` obligations. The selector length, outer prefix length, seed prefix length and dyadic threshold have their separate places in the exponent.

The general auxiliary development includes the Cauchy and continuous-limit lemmas, marginal and joint integration, null representative transport and model Fatou. The separate statements about a cross-resolution scheme use explicit `Compatible` and `Represents` hypotheses. No general construction of such a scheme for the printed real-valued averages is claimed here. The direct proof of the coded recovery cuts avoids the need for that construction. The checked dependency list in `receipts/direct.tsv` excludes both hypotheses and the scheme itself. This package proves the quantitative input to recovery. The remaining degree-theoretic recovery is outside this package.

## Reproduction

Use the exact versions in `pins` with the five binaries identified in `tools.sha256` on PATH. `PUBLIC` is the prepared A.4.3 directory containing its `RR`, top-level bridge files, `stock` and `build`. Set `OUT` to the combined private build directory containing `FirstJump/`. From that setup, run

```bash
sha256sum --quiet --check SHA256SUMS
bash replay.sh all
bash check-receipts.sh
```

For a source build of the dependencies, set the additional environment variables below to the extracted roots containing their original `FirstJump/` directories. The lead path is the original integration source tree. Then run `bash providers.sh` before `bash replay.sh all`. The provider script checks every source digest, rebuilds missing or mismatched objects in dependency order and verifies all object digests. Set `JOBS` to override its default of 3. The original monograph's `stock` modules use `-R stock`. The package consumes the internally developed providers on stock Lean. Mathlib is pinned for the separate external development and is absent from this internal import closure.

| Variable | Private source |
| --- | --- |
| CODING | FirstJump-Coding-Internal |
| SCALAR | FirstJump-Scalar-Internal |
| MAJORANTS | FirstJump-Majorants-Internal |
| MINIMA | FirstJump-Minima-Internal |
| TRANSFER | FirstJump-Transfer-Internal |
| SHIFTED | FirstJump-Shifted-Internal |
| ADAPTER | FirstJump-Majorants-Receiver |
| LEAD | martin/first-successor/2026-12-30/lean/integration |

`modules` is the topological order below `FirstJump/Internal/Estimates/`. Build the entry point `FirstJump/Internal/Estimates.lean` last. `targets` gives the 120 named roots. The import pins cover 449 public and 154 private objects. The 63 new modules compile with warnings as errors. Their source comprises 5,611 Lean lines.

`receipts/atlas.log` records the empty-kernel replay and type comparison of 3,748 declarations, 695 of them local. `terms.tsv` gives the local dependencies. `roots.tsv` records named theorem IDs from the proof export. The only axioms are propext, Classical.choice and Quot.sound. Both Lean's export checker and the independent Nanoda and Lean4Lean runs accepted the export. The latter two report 3,752 and 3,517 declarations under their own counting conventions. The 24 MB proof export is regenerated by `bash replay.sh external` and its digest is in `receipts/export.sha256`.
