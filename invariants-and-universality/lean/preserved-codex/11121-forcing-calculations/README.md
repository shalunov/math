# Realization spectra (§11.12.1) · forcing and column calculations

**Scoped result. The consistency theorem remains open.** This is a continuation on the original membership model. The target in `required/IU11121Rows.lean` is a definition. There is no proof declaration of `IU11121.RealizationSpectra` and no claim of numbered coverage.

## Source pins

* [Theorem geo:t:spectra](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1342-L1360), proof lines 1362–1370 and 1387–1405. The TeX blob is `da972ca469bce352e9ab5ee6363e88fdb1e833f6`.
* [Rosłanowski and Shelah, Measured creatures](https://shelah.logic.at/files/95202/736.pdf), Definitions 0.4 and 1.4, the setup of §2 on pp. 79–80, Theorem 3.2, Remark 3.3, the mixed iteration on p. 95 and Corollary 4.15. PDF SHA-256 `ad827c677d7cd3ce17382b1d1fb34f3ea332c530f0a7dc9f5a74ada582f86c7c`.
* [Carlson, Extending Lebesgue measure by infinitely many sets](https://msp.org/pjm/1984/115-1/pjm-v115-n1-p03-s.pdf), §§1–4, especially pp. 36–41, theorem part (2) at λ = ρ = ℵ₁ and θ = κ = ℵ₂. PDF SHA-256 `396082715973ea211c9d0ad2f6328ac570bb163c522701b915e43a48845223c2`. The code uses the countable extra families sufficient for the printed application. The two papers are sources for the mathematics and supply no Lean declarations.
* Public Lean providers retain their original immutable revision `29fd6902669998c50635824037f9ff843eaaa9ea` of shalunov/math. Each row of `providers.tsv` gives a module, path relative to `invariants-and-universality/lean`, Git blob, size and SHA-256. These include `CohenModel`, `MeasureGeometry` and the exact graph and sampling dependencies. The base has a single provider per module.

## Verified results and boundaries

### Ground and quotient

`IU11121.Forcing.ground_reduction` starts from `IU16410.ConZFC` alone and uses the previous countable-model theorem. In the resulting countable membership model it works for every supplied internal fair product and positive condition. It also handles any supplied family of earlier stages and a condition of the segment at the model's ω₂. These are universal implications. The theorem does not supply a fair product, a starting condition or an actual recursive stage system.

In Names, Meeting and Truth, ground sets serve as names. Atomic equality uses ground sets of matching triples, closure under stronger conditions, reflexivity, symmetry and transitivity. The countable construction meets the ground dense sets and the decision and failure tests for formulas with finitely many parameters. `Generic.members` describes actual membership through selected name entries. `Generic.truth` proves satisfaction for every `IU16410.Formula` on the displayed quotient, equivalent to some filter condition satisfying the recursively defined `Forces`.

Syntax, Sequence, Boolean, Bits and Union use actual ground Separation and Replacement instances. The random filter respects complements, binary intersections and increasing unions indexed by the ground model's own ω. The bit array agrees with every selected internally finite cylinder. This is an external array on ground indices. Empty set, pairing and union hold on the random quotient. These results supply neither an identification with a ZFC forcing extension nor extensionality, Foundation, the full schema in the quotient, a check embedding, or the valuation and internal generic required by `RandomOver`. No argument assumes transitivity or external well-foundedness.

### First model

Creature, Tree and Levels implement the ordinary finite masks, allowed words and minimum normalized averages, the one-bit random case, tree orders, top conditions, norms and front tests. `IU11121.Measured.positive_iff` reduces the front test to uniform cuts. In Weights, `common_base` clears denominators at each finite cut via factorials of the finite word counts. `integral_iff` proves positivity equivalent to one reciprocal lower bound with bounded integer weights satisfying every mask inequality at every cut. Growth proves `integer_growth_iff` and `integer_scale`. With C = 2^(2k+7), W = 2^C and δ the growth above the multiplier, the comparison is W · W^δ < (W+1)^δ.

Iteration defines internally countable supports, literal prefix restrictions, earlier-stage names and the segment order. `Split` uses the published argument order `M.Cofinality M.omegaOne i` and requires both stationary parts on cofinality ω₁. The random iterand is selected on Z. InternalTree defines the integer versions of the trees and their preorder using only model objects and relations. `StageMeaning` and `System` are explicit unproved specifications. The ordinary numerical equivalences do not automatically transfer to an arbitrary model.

The first outstanding construction is a suitable CH ground from consistency and a recursively realized system of names for those iterands with ZFC extensions. The properness, reading, preservation and reflection arguments yielding both regularity conclusions in that one extension are open. Neither positive-outer continuous agreement nor the sup-measurability conclusion has been installed as an axiom. The internal transfer to the purely atomic spectrum and setwise density is still needed.

### Third model

* Codes gives countable Boolean syntax, exact generation, substitution and equality modulo null events. `algebra_support` gives countable support on the actual event measure algebra. `factor` gives measurable factorization through a coordinate restriction.
* Regressive proves Carlson's §3 filter lemma at the relevant cardinals. Under ground CH on a regular well-order of size ℵ₂, for a supplied stationary set of points of uncountable cofinality and at most ℵ₁ regressive functions, `carlson_filter` produces a nontrivial countably complete filter containing the clubs and stabilizing every countable subfamily. The proof uses pressing down on bounds for countable restrictions, then counts the possible restrictions.
* PreserveFilter proves a countable subfamily suffices for upper bounds in the finite event measure algebra. For any Boolean-valued subset the supremum of inclusion values over ground filter members is attained by one ground member. `random_filter_laws` proves the resulting Boolean membership operation on the fair cube sends the empty set to bottom, sends the indicated ground sets to top, and commutes with countable meets. These are Boolean equalities for actual valuations. Their interpretation in a set-model extension remains open.
* Fresh proves independence of disjoint retained coordinates and a fixed fresh block, and proves the exceptional events in `omit_null` and `fresh_block` have measure zero for a given measurable test depending on the retained coordinates. These are individual product-law results.
* Patterns and Stabilize turn common countable readings up to injections and a.e. equality into stabilization of every coded mass. With eventual soundness for equal codes, a nontrivial countably complete filter and cylinder readings, `extend_bits` constructs a countably additive measure and proves that it extends the product.
* Transfer projects that measure to the open unit interval. `third_ordinary` takes the column data for every countable extra family, continuum and index cardinality ℵ₂, countable point supports, block hitting and omitted-coordinate avoidance. It proves extension on all countably generated enlargements, invokes the existing `open_synthesis` for one seed before all kernels and atomless marginals, and retains a nonempty graph family with no extreme. Its displayed premises are real unresolved inputs.

The GCH ground, internal fair product and genuine random extension at ω₂, ccc and cardinal transfer, support collapse producing the regressive codes and the residual quotient readings for arbitrary names are still needed. The filter proof does not produce `Columns` by itself. The fixed-test null calculations must be lifted to the simultaneous internal support assertions before the scheduler can be used there. The ground CH in the filter construction and the continuum ℵ₂ in the ordinary receiver concern different universes.

### Middle model and final join

The separate same-model preservation prerequisite in §11.12.2 is outside this delta. It has not been derived or imported. The actual linked middle extension and the final three-model synthesis remain open. No previous theorem is recredited here.

## Source order and verification

`modules.txt` orders the 23 new proof modules and one audit module in `src/`. The 15 earlier files in `required/` are the unchanged transitive prerequisites in `required-order.txt`. No other earlier module is required. All 17 original files were left intact. `dependency-digests.tsv` records the existing source and compiled identities for the 80 public and 15 inherited modules. `receipts/build-order.tsv` covers the complete named order and `receipts/imports.json` the direct imports. The receipt for the audit module contains the printed definitions, signatures and axiom checks. The inventory in `named.txt` covers 141 new named theorems and 16 donors.

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and a populated Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` with the packages in `receipts/toolchain.txt`. The stock club module was built directly from that checkout. Public sources are staged under their module names from the indicated manifest. The verifier takes already compiled public and inherited directories and an unused work path. It does not replay the prior proofs.

```sh
sha256sum --check SHA256SUMS
python3 check_delta.py --mathlib /absolute/stock --published /absolute/public-sources \
  --public-build /absolute/public-oleans --prior-build /absolute/prior-oleans \
  --work /absolute/unused-directory --jobs 3
```

The strict flags are `-j1 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. Each new module receives a separate `leanchecker -v MODULE` invocation in the fresh output directory. The verifier checks direct provider uniqueness, prior source hashes, the toolchain and Mathlib manifest. It records any inherited compiled digest differences in `base-check.txt`. The attached run had none. The named axiom inventory is restricted to subsets of `propext`, `Classical.choice` and `Quot.sound`. The normal source and receipts are included. No binaries, papers or public provider copies are bundled.

For this source publication, the 80 original public provider Git identities and 15 included retained prerequisite source identities match the manifest. The original run and structured standard-axiom audit are preserved; the large separate model-audit compiler transcript is not copied. Proof source and published receipt files are exact, and the original consistency gaps remain. No proof was replayed for this release.
