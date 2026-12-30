# §17.7.2 • Actual membership interpretation

This package checks an interpretation theorem. See the [complete numbered theorem](../1772-whole-prescribed-local-failures/README.md).

The entrypoint is `MixedBV.Ground.Relative.uni_val_mixed_interpretation` in `IU1772Relative.lean`. Its strict application is in `Check.lean`, with the full checked type and central definitions in `logs/endpoint.txt`. All new declarations below are in the namespace `MixedBV.Ground.Relative`.

## Exact inputs and scope

* The print is `shalunov/math` at `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, `invariants-and-universality/Source/Boundary-of-Universality.tex`, lines 5267–5291, followed by the proof. The preserved excerpt is in `statement.tex`.
* The only project root imported is the unchanged `IU1772Genuine` at `shalunov/math` revision `def0cac758365d5cfe9af6a6ee9bc4da5db27d27`, under `invariants-and-universality/lean/preserved-codex/1772-ground/`. Git blob `21def2e75c5e1eaf5d7c51432f34a153d17b98da`. The new entrypoint applies `MixedBV.Ground.uni_val_mixed_ground` directly. The original factor family, pointwise product order, atomic truth package, represented domain, W-name results and obstruction are retained.
* The supplied transitive set contains the standard code of the actual order, as expressed by `Contains`. The ground hypothesis `GroundZF` consists exactly of the previous twelve sentences `ModelsGround` plus first-order Separation. `Defin` is the finite derivation system for that schema, using membership, equality, Kuratowski pairs and fixed first-order abbreviations for ground certificates and the two atomic relations. Constants in the initial context belong to the ground. The abbreviation `GroundZF` does not assert full ZF or ZFC. Genericity is the original `Generic` on the very same `InternalForcing`.
* The optional `Height M` assumption is used only for the no-new-ordinals assertion. It says each ground set has rank below that of some ground ordinal. The proof bounds the rank of every valuation by the rank of its name.
* `Hyp M D L` uses ground GCH, a singular initial ordinal L and cofinality D in M. The ground scale is chosen from a set R of exactly the internally coded regular cofinal rows satisfying the printed spacing, including the limit condition. The set of choices is the internal power of D. No existence of an admissible row from GCH alone is claimed. The print takes such a row as given. `program` constructs the two successor tables and selected-site set for each row and choice. `Preserves.scale` and `Preserves.table` prove their transfer given preservation.

## Proved interpretation

* `certified` characterizes hereditary names with first-order ground certificates, using the inherited transitive-cover theorem. `forcing_truth` covers the complete logical basis of equality, membership, negation, conjunction and unbounded existential quantification. `Force` is monotone and uses ground existential witnesses. Truth at a supplied generic is equivalent to some condition of that filter satisfying this relation.
* `separate_name` and `power_name` produce ground names before filter choice. A subset name is formed from possible children of the original name at stronger conditions. The name for its power uses the ground's own power object of that set of entries. `generic_space` proves Separation, pairing, binary unions and internal powers in the extension. `Code.cross`, `Code.seq`, `Code.hosted` and `Code.winning` construct uniform ground names for products, sequences, candidate host families and covering families.
* The five tests use model sets for vertices, relations, indices, maps, finite restrictions, paths, neighborhoods, colors and sizes. The bipartite guest has exact cardinality, cap, two-coloring and diameter exactly three. Its host is unrestricted up to the vertex bound. Valency tests include reverse injections of neighbor sets. Forests use the finite induced restriction criterion and preservation of every finite distance bound. `cover_name` provides a transitive bound for an arbitrary family. `Code.all_families` and `coded_minimum` quantify over all the resulting codes, with no externally fixed roster.
* `display_code` proves judgmental equality of the formula across models. `display_matches` identifies represented regular-open satisfaction of the full display, its actual set interpretation, and a ground forcing statement at the supplied filter. `minimum_matches` gives the individual minimum equivalences. These results use the actual membership core.
* `power_names` constructs an internal surjection from the ground power object of X times the forcing carrier onto the extension power object of X. Here the ground domain is the power of the Cartesian product. `function_cover` bounds the possible values of an actual function by a ground function on its domain times the forcing carrier. `injection_cover`, `cofinal_cover`, `initial_preserved` and `cofinality_preserved` establish the size-bound cases. `preservation_iff` isolates every remaining collapse or shorter cofinal map.

## Exact open step

Read `target_iff` in `IU1772Criteria.lean`. For an internal scale V with index D, limit L, selection S, successor tables T and E, and selected set J, the missing assertions at the particular filter G are

```lean
¬ Forbidden B P G ∧ ∃ p ∈ G, Force P p
  (triple (Code.old B P hd) (Code.old B P hv) (Code.old B P t.selected.1))
  (displayCode (ground_space P B))
```

The reduction proves an equivalence, without supplying those assertions. A required construction for applying the earlier product proof is an internally indexed system of the locked factors on V, T and E with ground projection and factorization data for the actual order. `Contains` supplies only its external numbering's carrier and order code. It gives no model-coded coordinate maps or proof of internal closure, chain conditions and the needed site-specific name counts. The size argument alone does not treat the smaller domains. The separate `NamedAt` has external W-name patches, families and cardinalities. The ordinal labels cannot be reused wholesale. `site_eta` proves the ambient double-successor label belongs to the ground, and `incompatible_power` plus the final theorem prove failure of the extension's own power equality at those labels under ambient GCH. See the [numbered-result proof index](../../Recent-coverage.md) for the complete results.

No existence of a transitive ground, filter, ZFC extension or relative-consistency theorem follows here. In particular the package does not deduce a countable transitive model from consistency.

## Verification and reuse

Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. Run `python3 verify.py` for offline source and receipt checks, before rebuilding. `SHA256SUMS` covers the entire payload except itself. `sources.tsv` gives each new source and direct imports. `inherited.tsv` lists all 312 inherited source identities in dependency order, with exact paths at the public pin and SHA-256 plus Git blob IDs. It contains 310 public sources and two generated Mathlib ZFC staging sources. `flatten.py` is the pinned historical staging script for those two. `imports.py` checks their contents against the pinned Mathlib originals without writing them. The inherited nominal import list is in `logs/stock.txt`, recorded by `Imports.lean`. The remaining Lean and upstream package imports are covered by the toolchain and package manifest.

For a new build use an existing verified Lean search path for that exact `IU1772Genuine` package with the two staged ZFC modules before stock Mathlib. Leave this delta out of that path. Optional source roots may include the public repository checkout at the named revision. In a fresh extraction run

```sh
python3 imports.py "$MATHLIB_ROOT" "$PUBLIC_REPO_ROOT"
bash build
python3 verify.py
```

The build places the extraction first on the search path. It compiles only the modules in `order`. It does not compile or replay inherited modules. The checks apply the endpoint, run an independent kernel replay from the single stock root, audit every new declaration for axioms, and run leanchecker on the terminal module. The higher heartbeat limit for `display_code` allows definitional comparison of the full syntax. The independent replay excludes only three generated unsafe recursion helpers, explicitly logged. The 640 replayed declarations include 253 theorems, with 112 named checks. Only propext, Classical.choice and Quot.sound are permitted by the audit. `logs/status.txt` records all four exit statuses. Lean log order can vary across systems. The archive contains no compiled objects.

### Public-source handoff

All 310 public source rows match immutable repository bytes. The two ZFC staging transformations match the exact `Basic` and `Rank` hashes from pinned Mathlib; the embedded PSet source slice matches the pinned original byte-for-byte. The checked interpretation needs the specified pre-existing ground and forcing inputs and does not construct the locked-factor decomposition or supply the full internal display.

All Lean files retain their original bytes; no new compiler or kernel replay was run for this release.
