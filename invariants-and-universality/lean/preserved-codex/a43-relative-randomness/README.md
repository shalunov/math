# Edition XII §A.4.3 | Lean source and verification

The proof entry point is `import RR.EditionXII`. See **ATLAS.md** for the clause-by-clause comparison, quantified interfaces, dependency paths and verification of the historical question.

| Declaration | Result |
|---|---|
| `RR.editionXII_A43` | Arbitrary internal invariant maps in every ZF model satisfying AD and DC, and the ordinary ZFC Borel-lift theorem |
| `RR.editionXII_graph` | Same result with the internal map given directly as a degree graph |
| `RR.editionXII_with_Sacks` | Both settings and the negative answer to the stated fixed-index question |
| `RR.Internal.ad`, `RR.Internal.ad_degree`, `RR.Internal.ad_via_law` | Direct representative proof, graph conversion and second assembly |
| `RR.borel_degree`, `RR.borel` | Degree-quotient and real-lift formulations |
| `RR.fixed_index`, `RR.sacks` | Jump equality on a cone for one invariant raising index and the historical corollary |

These are closed Lean theorems. The hypotheses of each setting occur inside the printed assertions. There are no additional recovery, extraction, definability or uniform transport assumptions. The internal theorem is interpreted over models of ZF, with the model's own naturals and reals. It makes no consistency claim.

## Verify the receipt offline

Run from the directory containing this file. A Python 3 standard library and GNU coreutils suffice for this step.

```sh
sha256sum --quiet -c SHA256SUMS
python3 verify.py
```

This checks the source inventory and stored evidence, regenerates the atlas tables from the term data and verifies the dependency paths. To run Lean itself use the replay below.

## Rebuild

The checked Linux environment used Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Place Lean in `../deps/lean` and the matching Mathlib checkout with its Lake dependencies and compiled cache in `../deps/mathlib`. For a new environment only, the optional `./bootstrap-deps.sh` downloads the pinned public toolchain, libraries and cache into the empty sibling dependency directory. It does not upload sources. The proof sources are enclosed. The replay materializes exact already-public stock providers from the commit pinned in `prepare.py`, checks their SHA-256 values, and reconstructs the split evidence tables. It uses the current Git checkout if it contains that commit, or fetches the pin once into a separate local Git repository. To use a different checkout, first run `python3 prepare.py --stock --book /path/to/checkout`. Existing matching sources are reused. The optional cold network bootstrap was not rerun for this handoff.

```sh
JOBS=2 ./replay.sh all
```

The individual modes are `providers`, `build`, `clients`, `kernel` and `fresh` in that order. Use an empty build directory for a full source replay. The default job count is three. The recorded hashes are for the specified Linux toolchain. The build uses `-DwarningAsError=true` for every project and provider source, including both independent statement clients. Tool outputs go below `build/` and `logs/`. The supplied verification evidence stays unchanged. `bootstrap-deps.sh` is unnecessary with existing pinned dependencies.

## What was checked

* The assembled tree contains 450 RR files, four supporting modules and two independent imported clients. The original lift client `Endpoint.lean` and the two audit tools are additional checks. The 456 modules in the receiving environment were compiled from source. Their object hashes are in `evidence/LocalObjects.sha256`. Source and object identities of the 285 model modules from the walk and all 68 extraction sources passed their original checks. All 107 earlier local object hashes also matched.
* The first pass used the pinned book object cache. A separate clean build of the 182 required stock providers checked the object hashes and the 147 companion files used by that pass. `StrictStock.mk` adds the strict warning flag to the stock rules. `stock.tsv` records 193 stock source files from the provider checkout at `8460a860bba650934c176d30c69b5152e1217967`. Eleven are outside this import closure. The statement pin is a different commit. Third-party attribution for the fixed point modules is in `stock/FixedPointTheorems/`.
* `InternalCheck.lean`, `PrintedCheck.lean` and `Endpoint.lean` recheck the expanded types in separate processes. `AllAxioms.lean` examines every theorem declaration in all project modules using Lean's `collectAxioms`. The 4,230 entries have 4,220 distinct names. Repeated entries are generated names present in multiple modules and have identical axiom lists. Each inspected principal theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. The complete audit is in `evidence/Axioms.txt`. Its theorem count includes generated declarations.
* `evidence/NamedReplay.txt` records the bundled `leanchecker` replay of the 13 specified modules from their imports. `evidence/InternalFresh.txt` records `leanchecker --fresh --verbose InternalCheck` with the local provider path, including all transitive imports of the internal branch from an empty kernel environment.
* `KernelAtlas.lean` loads both checked clients and starts with every theorem in the 456 project modules plus named targets. It reads the kernel types and bodies recursively, includes inductive blocks, rejects unsafe and partial dependencies and checks the axiom set. It passes all 54,322 declarations in this dependency set, including 5,704 local declarations, to Lean's `Kernel.Environment.replay` on `mkEmptyEnvironment`. It checks every replayed type against its original and tests that all named targets are theorems. The code runs solely as a verifier. It contributes no premise or proof term to the results. `evidence/Kernel.txt` is the final receipt. This checks the Mathlib dependencies actually used, with no assertion about unrelated Mathlib declarations. Both replay procedures use Lean's kernel. The word independent refers to separate receiving clients and fresh environments, without a claim of verification by a second implementation of the kernel.
* The final receipt includes the two explicit Walsh clients and the generated equation for their index-domain definition. The dependency and axiom tables are split for delivery and reassembled by `prepare.py`.

