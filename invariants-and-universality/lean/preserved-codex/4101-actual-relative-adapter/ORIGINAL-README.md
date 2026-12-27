# §4.10.1 relative-model inclusion

The checked adapter is in src/IU4101ActualRelative.lean. It uses the original IU823FO.Model carriers and IU4101ADRecoding.membership on each side. Its embedding is IU222FO.ActualRelative.compare p with both projections unchanged. No new model or parameter is selected.

* initial, line 21, converts that embedding interface to IU4101.Initial. Its proof uses no axioms.
* inclusion, line 33, gives IU4101DictionaryInitial.Inclusion (inner p) M using compare p directly.
* innerOmega, line 38, derives the literal IU4102.omega property from the existing model's infinity, extensionality, empty-set axiom and verified successor computation.
* parameter, line 59, records the original inner pure ZFC theorem, shared omega, image of innerGraph p equal to characteristicGraph p, and image of innerReal p equal to p.
* reads, line 67, matches the native number operation and both graph reads. It transfers Fits at every internal word using the existing dictionary theorem.
* matrix, line 87, transports membership in one given inner matrix. The outer matrix must be supplied with equality to its image. Neither the existence of a preimage for arbitrary matrices nor the presence of any outer ladder is asserted.

The difference in parameter types matters. Brief824.Relative.real_code_inner_model requires Brief824.code, whose second conjunct asserts well-foundedness of an edge relation. Its fully specialized type is checked in checks/Types.lean, with that requirement explicit. The native parameter of the §222 binding has Brief824.real. The existing binding obtains its exact inner structure from the same underlying construction through real_inner_zfc. The adapter uses the existing actual_inner_zfc proof on that structure. It does not pick witnesses from an existential for a different carrier. This is only the requested model inclusion and finite transport.

## Verification

The source roots are shalunov/math under invariants-and-universality/lean. The input revisions are 052a8760a2de3c14d9523ef2d5706efcf780f786 for the relative-model package and 59295ab08e2ee6b8c3cbe7c04fcdb4f707dea208 for the actual binding and dictionary. The package tree pins are recorded in metadata/tree-pins.tsv. The three requested source blobs matched exactly.

The checked transitive imports comprise 318 monograph modules and the 91-module source closure of Mathlib.Basic.ExistsUnique. The 114 matching previous objects were reused. The remaining 204 original monograph sources and 91 package dependencies were compiled once for the import environment. The phase 2 ready count includes the Mathlib root as an additional ready prerequisite. The exact Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. Its two transitive packages used here are Batteries and ImportGraph. Lean 4.35.0 and the two checkers are identified by checks/lean.version and checks/executables.sha256.

metadata/closure.tsv and metadata/math.tsv identify original sources. metadata/verified-dag.tsv records every source hash, object hash and resolved dependency as checked with lean --deps. checks/exits.tsv records the strict commands and exits. checks/axioms.log has the seven declaration types and their axiom lists. checks/kernel.log and checks/paranoid.log are separate named replays of IU4101ActualRelative only. checks/verified.log records the final audit. No archive was created or uploaded.
