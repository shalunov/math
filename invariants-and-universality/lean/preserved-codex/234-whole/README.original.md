# Corollary 2.3.4 — Simultaneous separation

The whole theorem is **IU234.Direct.printed_simultaneous_separation_2_3_4**
in [IU234Whole.lean](src/IU234Whole.lean#L12-L16). It has no provider,
rank, graph, choice, or collision hypotheses. The original conditional
assembly in namespace IU234 is retained unchanged for provenance.

## Scope crosswalk

[Least-Supports.tex L777–870](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L777-L870)
has label `ls:cor:resamplebudgets` and blob
`cc5914632bfe63be2cff27afa98e0d1dbfe70de7`.

| Printed scope | Checked interpretation |
| --- | --- |
| L770–783 and L790, data and quantifiers | `Weights`, `Ew`, `Ed`, `ER`, `Row`, `Simultaneous`, `Copy` and `Row.result` in the frozen modules. Countable index types include empty and finite types. Reductions are Borel and preserve and reflect the relation. One continuous injective self-reduction serves every row inside the prescribed residual set. Its alternatives use propositional disjunction and actual saturation via every competitor value. |
| L785–786, Σ³ products | `rival` in IU234Rows and `trial` use bijections with subtypes of ℕ for product and competitor indices. `density_alternative` applies the category part of the public §2.3.3 theorem on the concrete Boolean bank. `density_scheduled` applies the original simultaneous transport, preserving its same first-free map. No classification or row symmetry enters. |
| L795–809, density obstruction | `IU234RankSlice` unfolds the actual additive hierarchy and decomposes third-level codes into countably many Gδ sets. `prefix_irrelevant` removes the finite prefix. The infinite clipped tail is enumerated by an equivalence and reindexed by a Cantor homeomorphism. The public §2.3.1 `restricted_codes_meagre` uses finite-change zero-one, the complement homeomorphism and Baire. `slice_meagre` transports it to this exact slice. A meager Gδ is nowhere dense there. |
| Direct replacement for the FKK step | `IU234ClipStep` avoids one piece on a whole relative cylinder. `IU234Nested` selects positive dyadic children by finite unions. Coherence and nested support give permanent exclusion in the limit. `IU234ResidueCount` counts exactly the quotient plus a remainder indicator. The prefix error is bounded by (prefix length + 1)/n and the residue fraction by 2⁻ᵏ. `no_extension` in IU234DensityIdeal proves the obstruction for any ideal whose membership is density zero and `inputs` supplies the explicit ideal. No general ideal-extension theorem is used. |
| L810–818, prescribed density copy | The frozen `IU234BlockCounts`, `IU234Repeat`, `IU234FirstFree`, `IU234Placement` and `IU234Carry` prove both directions of the dyadic limit, the synchronized filler, exact consecutive repetition and simultaneous transport. |
| L787–788 and L819–865, arbitrary weighted arm | `local_provider` in IU234Witness applies §2.3.3's actual `select_on_projection` on the Borel incidence set in the Baire completion. The off-projection equality and reduction establish a global homomorphism. The weighted provider uses finite support and `weighted` instantiates the frozen `from_forwarded` and `weighted_products` with the original `weighted_common_copy`. All positive null weights with divergent total are quantified. |
| L790–792 and L867–870, directed primeness | `IU234Graph` proves weighted equivalence, closed partial-sum bounds, additive rank two, the density Borel graph, measurable block coordinates and the normalized Hamming metric with the actual finite product topology. The frozen `directed` uses the literal identity competitors and `ThirdPower.Perp` in both directions at the harmonic specialization. |

## Verification

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The ordered manifest `source-order.tsv` gives all 159 distinct reachable
non-Mathlib modules, direct imports, source and object SHA-256.
The 134 immutable public inputs are referenced by repository revision,
path and Git blob. They include [§2.3.3](https://github.com/shalunov/math/blob/44ed2797459d44979fca6781d27d743bbf547a38/invariants-and-universality/lean/preserved-codex/233-whole/src/IU233.lean),
blob `293cca756b6b89c8dc89f794fc064c275e15eb76`. Its seven exact sources
were compiled unchanged as dependencies. No new proof or kernel replay of
§2.3.3 was performed.

The 16 previously checked local sources in `frozen/` and their objects
match the earlier order SHA-256
`922c57b3dd48751256ba2c31b77ff49bffc6764d93f8780f3f46225a13e9ed8a`.
No old local proof was rebuilt. `original/` retains original receipts and
the public §2.3.3 order. The nine new modules in `src/` have independent
compiler and named kernel logs under `receipts/`. Compiler flags include
trust zero, warning-as-error and disabled automatic implicits. The separate
heads and axiom reports include the closed terminal theorem. All 54 named
declarations passed the standard-axiom filter.

Verify `sha256sum -c MANIFEST.sha256` at the root. The TSV lists each
external source under `shalunov/math`. With the exact compiled imports on
LEAN_PATH and stock Lean on PATH, run `bash checks/changed.sh fresh-check`
to check just the nine new modules in a fresh output directory. The package
contains source and receipts only. It excludes compiled objects and archives.
