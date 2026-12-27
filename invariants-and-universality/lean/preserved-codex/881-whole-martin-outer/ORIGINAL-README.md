# Invariants and Universality §8.8.1

## Checked endpoint

The final module is `seal/src/IU881MartinOuter.lean`, Git blob `6566bacaee213ee406b9afed7975ec3596b63e04`. The two universe-polymorphic heads are

- `IU881.Freeze.no_failureCode : ∀ M : IU823FO.Model, IU823FO.AD M → ¬ IU881.Freeze.failureCode M`
- `printed_martin_outer_factor_8_8_1 : ∀ M : IU823FO.Model, IU881.Printed M`

The audit in `seal/run/receipts/IU881MartinOuterAudit.strict` checks these types and expands the original statement. Internal AD is inside `Printed`. For all finite or countable internal lists, the Martin-outer product comparison is equivalent to the inner product comparison. Every internal ultrafilter on degrees between Martin and the Martin-outer product in Rudin–Keisler order equals Martin. The reducing maps and all tested subsets are objects of that same model.

The manuscript is shalunov/math at `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, under `invariants-and-universality/Source/`. See `InvariantChoice.tex` blob `2cc034353cd9a50c6549fd7924becdadce71f143`, lines 1137–1170 and 3489–3782, and `iu-viii-main-decoder.tex` blob `59e9425ed508f4fb50128c1a298659189488209e`, lines 14–88.

## Proof route

1. `IU881FiniteScalar` through `IU881BorelGap` build signed cuts and pairs of signed cuts, internal dyadic roots of unity, finite character sums, inversion and Parseval. The transform keeps the grid volume factors. Grid depth is a model natural. Translation outside the centered cube of radius 1/64 gives defect at least 1/128. The shear calculation uses five disjoint even powers 0, 6, 12, 18 and 24, so the digit tag returns. A direct quadratic estimate bounds the charged mass of each sector by the packed mass and a telescoped variation cost. The resulting coefficient 40 exceeds the four sector charges of 9 each. This proves a uniform bound without dividing by the spectral mass. The zero frequency uses the existing finite factor path bound. Cylinder approximation and generator transport then give the same bound for bounded Borel functions on the original tape and tags. The systems use prefix length and width (0,2), (0,4), and (2,4).
2. `IU881FeatureFold` through `IU881Straightening` use finite tensor products of unit two-vectors. The product formula and the two distance estimates convert the all-child square comparison into concentration, with a coded choice of a common center sequence. The least-live singleton has just one representative. The proof needs digit tags and no further finite label cocycle.
3. `IU881StoppedSeries` through `IU881TailChoice` compare stopped sums with their tested conditional costs, control the peak predictor and realized probabilities, and align the adjacent and staggered blocks. `IU881SectionNull` through `IU881ExcludeFree` exclude the free tail. On a fixed observation fiber, the internal tree estimate discounts twice the unit bound by eight times accumulated quadratic deviation. Backward Cauchy–Schwarz and the fair cover tests make each safe fiber null. This forces eventual correctness of the revealed predictor.
4. `IU881ReadTag` through `IU881SingletonRecords` recover the tape from the observation, a restart index and finite prefix data, retaining the leading bit. The record tests, simultaneous numerical approximation and coordinate permutations produce one finite table for all the required children away from one small open window. All stages use the same native fair graph, least-live observation and internal natural numbers.
5. The `seal` modules apply the existing board estimates to the fixed right tape given by the base. Finite loss is at most 1/16 at every internal depth. The increasing union of loss events leaves a Borel set of mass at least 15/16. On this set the shadow pair has equal output degrees. The decoded join computes the base, hence so does the first output, contradicting the original obstruction. The final module uses `IU881.Freeze.printed_obligation` to close both printed clauses.

The first head also has the premise type needed by `ordered_matching_of_no_failureCode` in the existing `IU891Assembly` at `4d3418afcdedde0bde5ea40c396ef0a2caff0896`, blob `76a248e15b49fac825036ab806b4a95325d7c7e3`. This delivery claims only §8.8.1.

## Sources and dependencies

`Delivery.tsv` gives an ordered crosswalk of 826 external proof modules and 121 new modules. Each row records the direct imports, source path, Git blob, source SHA-256 and object SHA-256. Plain commit revisions refer to shalunov/math. The 42 `blocks` rows use the exact source order from the earlier publisher-held archive `IU881-block-comparison-2c7cca07.zip`, SHA-256 `5cf8d844adc998c73f34e6a457903893c8996ea3b6ec3402f56c168d9280eb52`. The `custody:` value is the Git blob of its source order, `2c7cca07583971fba6c79020fa8852e4e3b66aa8`. The paths in those rows are relative to that archive. The imported `IU881BlockComparison` blob is `2912532b6a5c24cab686dcce23af7e9b1c6df01e`.

The new `scope` and `seal` rows use paths relative to this package. Their `local:` values are the Git blobs of the original order files. The first 113 modules are in `run/source-order.tsv` (`694b1797bfc1a985629e023c7644587d677d8097`). The last eight are in `seal/run/source-order.tsv` (`1aa7816e5c5d916d8094f516aa89748d997c83bc`). The two original provider lists preserve their stage-relative paths. The second stage imports the first stage's 112 proof modules, 68 additional public decoder dependencies and `IU881Obligation` alongside the 757 first-stage providers. The new decoder imports through `IU863BoardBound` were compiled from pinned public sources and matched their existing object hashes. The import list, preparation script and log are under `decoder/`. Previously checked sources and compiler objects are excluded from the source delta.

The original statement is `IU881Statement`, blob `49f36dbc04e0b353d9caed156ca8c82db1c89800`. The reduction is `IU881Obligation`, blob `26150f90c013186de3e201472a7220af6530e61f`. The underlying compiler is Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `Platform.tsv` records 925 platform modules, including Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Verification

Each stage contains the original strict compilation and separate named stock kernel records under `run/receipts/`. `Receipts.tsv` maps each new source to both logs. Strict compilation used `-t0 -j2 -DautoImplicit=false -DwarningAsError=true`. Each kernel receipt records one named `leanchecker -v` replay and zero exit. The two audit modules report 1,345 new public heads, including 1,013 theorems. The axioms of each final theorem are exactly `propext`, `Classical.choice` and `Quot.sound`.

The first stage preserved the 51-module checkpoint in `Base.txt` before continuing with 62 new modules. Each receipt binds the preceding order prefix, stage input manifest, source and compiled object. The original scripts and logs are included. The complete package can be checked offline without invoking Lean by running the following from its root.

```sh
sha256sum --check --quiet SHA256SUMS
python3 verify-chain.py && python3 verify-receipts.py
(cd seal && python3 verify-chain.py && python3 verify-receipts.py)
```
