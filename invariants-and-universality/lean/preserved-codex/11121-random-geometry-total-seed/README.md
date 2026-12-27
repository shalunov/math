# §11.12.1: Random-extension geometry and a total colored seed

This is a checked partial development of [Realization spectra, §11.12.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1342-L1405). It extends the [published disjoint-row escape estimate](https://github.com/shalunov/math/tree/629414fdcd754ab8271f3052f9aa76c3d11df247/invariants-and-universality/lean/preserved-codex/11121-disjoint-row-escape).

- [`outer_plane`](src/IU11121RowsOuter.lean#L60) and [`outer_section`](src/IU11121RowsSections.lean#L21) prove the generic readback for arbitrary named events and sections in the actual random extension, with their mathematical law and sampled/reflecting data explicit. The proof uses recursively interpreted codes, finite cover costs, fresh-block hits and omitted-coordinate avoidance.
- [`rich_product`](src/IU11121RowsGeometry.lean#L59) constructs the actual random extension and rich planar pair at an uncountable internal index set over a countable presented ZFC ground model.
- [`total_seed`](src/IU11121RowsSeed.lean#L41) constructs one injectively indexed real map with a coloring and its total trace. The positive-section abundance, null trace, and selection run on the original product. The theorem assumes the displayed ground and extension successor-cardinal relations and the extension bound on the continuum; it does not prove those hypotheses consistent.

The three realization spectra, in particular the full named graph constructions and remaining consistency directions, are not proved here. No numbered coverage credit is taken.

## Verification and exact reuse

The [original source/object order](IU11121RowsSeed.tsv) traces 603 project modules to the exact checked endpoint and audit. Resolve the 486 public donor rows at their immutable commits and the six non-project roots at the [Mathlib pin](PUBLIC-MATHLIB.tsv). For the 21 already-published modules, read the exact [previous-publication map](PREVIOUSLY-PUBLISHED.tsv) instead of looking for local copies. The remaining 96 modules (95 proof modules and one terminal audit) are included: prefix paths marked `RecursiveSchedule` in the original order with `RecursiveSchedule/`; new paths otherwise stay as listed.

The [check table](CHECKS.tsv) binds the strict compiler and named-kernel passes to the original source/object hashes and hashes of the original records. Exact public-safe outputs are included, including the terminal types and axiom audit (223 declaration names, standard-only or no axioms). Path-bearing private invocation records and generated binaries are not copied. [SHA256SUMS](SHA256SUMS) verifies this public selection.

Use Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the resolved dependency modules on the search path, compile in the recorded order with `lean -t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` and replay with `leanchecker -v`.
