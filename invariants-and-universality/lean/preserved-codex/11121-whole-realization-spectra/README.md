# §11.12.1: Realization spectra

[`IU11121.Spectra.FreshRows.realization_spectra`](src/IU11121RowsRealizationSpectra.lean#L10) proves the [printed theorem](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1367-L1378): `IU16410.ConZFC → IU11121.ThreeModels`, using the formalization’s set-sized ZFC model convention. No transitivity, countability, or GCH is assumed of an externally supplied ground. All three models extend Lebesgue measure to every countably generated enlargement.

| Model | Kernel realization criterion, almost everywhere | Extreme extensions |
| --- | --- | --- |
| First | Purely atomic | Setwise dense |
| Its extension by ω₁ random reals | Has an atom | Always exist; density can fail |
| Carlson’s ω₂-random model over a GCH ground | Arbitrary | Can be absent |

In the last model one seed is chosen before the kernel and works for every atomless first marginal; the kernel’s readout is fixed before the marginal is chosen.

## Verification and replay

The annotated endpoint and [original strict output](receipts/terminal.strict.log) give the expanded statement. [Original independent named replay](receipts/terminal.kernel.log) and [source/axiom audit summary](receipts/audit-summary.tsv) identify the checked artifact. The original audit covers 3,698 declarations, with only `propext`, `Classical.choice`, and `Quot.sound` as possible axioms. The endpoint uses exactly these three.

The numbered `receipts/order-*.tsv` files concatenate in filename order (skip each header) to give the 1,785 production modules in dependency order, with exact source and object digests. The path column is repository-relative. A dot in the revision column means the checkout carrying this manifest; every other revision is an immutable pin. 853 byte-identical public dependencies are reused. `receipts/checks-*.tsv` identifies the original successful strict and independent named checks for the 932 newly published modules; record digests bind the original records, not rewritten path-bearing transcripts.

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with the [Mathlib dependency lock](receipts/mathlib-lake-manifest.json). In the pinned Mathlib environment, put an empty object directory first on `LEAN_PATH`. Check out each source at its indicated revision, confirm its digest, then build in the listed order from each source directory with `lean -j1 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o OBJECT_DIR/MODULE.olean MODULE.lean`. Run `leanchecker -v IU11121RowsRealizationSpectra` against those objects from the object directory. The original production check and independent replay succeeded. This directory contains no compiled objects and does not change the default project build.
