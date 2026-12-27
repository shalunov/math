# Corollary 3.2.4 · Sharp multiplicities

**The ZF+AD reading is checked in one membership model. The complete two-reading result remains open.** This archive is for private proof review. It makes no publication or numbered coverage claim.

The source is [Canonical-Equivalences.tex, lines 314–353](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L314-L353), label `ce:thm:rainbow`, Git blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`. The manuscript is included under `receipt/`. Lines 14–28 give the family conventions. Lines 45–71, 169–185 and 193–257 supply incidence, unary blocks and the tagged classification.

## Start here

* [Expanded endpoint](src/IU324Expanded.lean#L11) · `IU324AD.printed_sharp_multiplicities`. Its only parameters are an arbitrary `IU823FO.Model` and `IU823FO.AD` for that model.
* [Bundled endpoint](src/IU324InternalAD.lean#L134) · `IU324AD.sharp_multiplicities_3_2_4`. [Fresh environment printout](receipt/printed.log) and [expanded axiom receipt](receipt/IU324Expanded-axioms.log).
* [Project source order and hashes](receipt/project.tsv), [complete loaded module order and hashes](receipt/closure.tsv), [verification totals](receipt/closure.log).

## Printed clause crosswalk

| Manuscript | Checked declarations in IU324AD |
| --- | --- |
| 14–28, 315–323 · carriers and well-ordered families | `space_iff`, `hat_iff`, `inputs_iff`, `countable_iff`, `Coloring` and `prescribed_upper` use actual graphs, a well order, varying arities and unordered inputs. The final self-injection factors through any given injection. |
| 326–330 · faithful quotient | `switch_shape`, `pin`, `recover_bits`, `diagonal`, `force_faithful` and `tagged_faithful` use permanent pools and an independent switches indexed by an internal real. The identity isomorphism is supplied by the actual §3.2.1 system. |
| 332–339 · proper principal filters | `filters`, `transport`, `tagged_equal` and `simultaneous` identify the families of all nonempty-index intersections, including the empty set as a possible value. |
| 341–345 · internal counting | `indispensable`, `generated`, `mark_correct`, `encode`, `count_bound` and `simultaneous_bound` give the generator and fiber embeddings. The induction over a definable set of failures uses the model's Kuratowski finiteness. `no_shrink`, `numbered`, `cancel`, `term_arithmetic` and `maximum_iff` use model finite ordinals. `PowTwo`, `Minus` and `Choose` express cardinalities of the internal powerset, ordinal difference and k-subsets. The coefficient is choose(2^j − 1 − j, n − j). |
| 347–352 · sharpness | `thin_ad`, `Thinning.commutes`, `Thinning.venn`, `pools`, `Venn.inj`, `Venn.indispensable`, `Thinning.all_meets`, `all_choices`, `prescribed` and `sharp` work with the given arbitrary graph. The composite preserves every nonempty internally coded family of small sets. The intersection is separated in its union. The proof uses a member to witness smallness and one unique support for the whole family. |
| 315–323 · exact minimum and examples | `witness_coloring`, `witness_read`, `optimal`, `sharp_iff`, `initial`, `rainbow` and `four` give both optimality directions, one fixed intersection-family graph per arity, exact attainment, values 1, 1, 1, 4, 11, 55, injectivity for pairs and triples, and a four-to-one coloring that stays noninjective on every copy. Only the six evaluations use standard numerals. |

## Input and verification records

Lean 4.35.0, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. See `ad/receipt/stock-pins.txt`, the package manifest and binary and archive digests. Standard toolchain and package bytes are external.

All project dependencies in `ad/receipt/inputs.tsv` are public at shalunov/math `c45afcbbe602389da18657f8195c7758edfd61d8`, with the selected upstream manifests in `ad/receipt/upstream/`. There are 206 public sources under `ad/imports/` plus the retained public `src/CanonicalEquivalences.lean`, Git `6e63b0f42bc9afddbffbb2aefaf56f009c59eca5`. Its existing object was used unchanged. The §3.2.2 portable nominal chain is included. No private receiver or old IU822 internal model is an input. The single-model producers are `IU311Internal.printed_canonical_3_1_1` and `CE321.eqcanon_internal` with `CE321.ordinal_projection_311`.

The archive root corresponds to the recorded project root. The 17 new modules are under `ad/src/`. `ad/verify.sh` records the strict compilation, separately named stock leanchecker invocation and separate axiom queries. Each new source was checked with trust zero, automatic implicits disabled and warnings as errors. All 205 explicit theorem declarations were queried. The endpoint depends on propext, Classical.choice and Quot.sound. The public imports used trust zero. Their raw outputs are in `ad/logs/`. The original public input build script and the owner-side closure comparison script are retained as records. The latter also compared 4,757 stock or retained source and object pairs with the frozen previous environment. Neither script is needed to validate the delivered source digests.

Check the archive with `sha256sum -c SHA256SUMS` at its root. The project manifest lists actual nominal order, archive paths, SHA-256, Git blobs and imports. The larger environment manifest covers all 5,703 loaded modules, including stock packages. `ad/receipt/environment.tsv` contains the original absolute object locations. Compiled objects are identified by digest and excluded from the source delivery.

## Ordinary boundary

The frozen separate ordinary comparison archive has SHA-256 `6d22d477a4d0374fd8d307bed173903ee53e0e8e1de98c0fc5cf65edca71cc70`. It supplies `CE.ColorCopy` and `IU324.UnaryFree`, prescribed-copy comparison, realization and `IU324.prescribed_optimal`. Its inputs and outputs were left unchanged.

The first missing ordinary theorem is `IU324.CountBound` at [SharpMultiplicities.lean lines 401–412](https://github.com/shalunov/math/blob/d56750bafa70bf493f4d61a6fda7e36075bd5a04/invariants-and-universality/lean/preserved-codex/324-conditional/src/SharpMultiplicities.lean#L401-L412). For positive n and every finite family Z it requires an embedding of the n-element generators of Z into Fin (R n). The other outstanding ordinary inputs are `IU324.CountExtremal` and `IU324.InitialValues`. The public receiver defines these contracts. The public search recorded in `ad/receipt/current-coverage.txt` yielded no corresponding exact producer. The internal arithmetic above concerns arbitrary membership models and does not bind these ordinary hypotheses. No protected ordinary calculation was retrieved or repeated.
