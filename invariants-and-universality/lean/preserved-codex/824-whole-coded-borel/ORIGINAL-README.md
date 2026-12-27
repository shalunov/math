# Invariants and Universality · Corollary 8.2.4 · inv:c:zf

This source delta proves both clauses in arbitrary first-order membership models of ZF. The manuscript is InvariantChoice.tex, lines 205–253, commit `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, blob `2cc034353cd9a50c6549fd7924becdadce71f143`.

## Entry and scope

Import `CodedBorel824`. The file `src/CodedBorel824.lean` contains both endpoints.

* `Brief824.inv_c_zf` gives the conjunction with conventional Borel expression codes, one real coding every basic-open preimage for the function, and internally finite tally programs. The variables for both assignments range without an invariance hypothesis.
* `Brief824.corollary824` proves the original `Brief824.Corollary824` using the circuit and register representations. The checked `Brief824.Ordinary.statement_iff` identifies the two statements. The interpretation of reals, time, oracle computation, well-foundedness, and cones uses the model's membership relation.

## Proof guide

1. `ParamBoard824` and `Pointwise824` use the generic board theorem from `I8111Read` at an actual parameter. The `Opt` modules and `Analytic824` prove selection on a positive coded piece and produce a forcing counterplay. `Maximum824` combines the candidate names on their maximal Boolean domain.
2. `Presentation824` presents the order of positive codes under inclusion modulo null events. `GenericNor824` and `GenericPoint824` identify membership in a generic filter with evaluation at one real for every ground code, using the model's own nodes and internal evaluation sets. `ReadAny824` and `GenericWinner824` read the strategy real. `GenericDefeat824` meets the internal counterplay set. `LiftDefeat824` transports its coded refutation. `FullName824` proves that a positive exceptional region would give a contradiction in the same extension.
3. `RankedMaximum824`, `InnerGames824`, and `RelativeGames824` apply the paired-real argument and the same-code rank transfers in the original parameter inner model. `CountableFinish824` applies the forcing step to a countable model. The passage to countability uses an elementary hull of the original arbitrary ZF model. `LowerClause824` transfers the entire ideal assertion back by first-order elementarity. `IdealFinish824` gives the function conclusion by the principal ideal construction.

Choice and DC for the game and selection arguments are obtained internally at the ZFC stage. External countability is discharged in the proof. No ambient AD or external completeness of reals appears in either endpoint.

## Verification

* `checked/receipts/Endpoint.log` gives the literal statements and proof terms at lines 3–36, followed by the expanded definitions and key checked types. `Types.log` records the new APIs and `Axioms.log` records transitive axiom checks. The three stock Lean axioms are propext, Classical.choice and Quot.sound.
* Each new module has original `.compiler.log`, `.deps.log`, `.kernel.log` and `.json` files in `checked/receipts`. The compiler flags are `-t0 -j1 -DwarningAsError=true`. The independent checker was invoked as `leanchecker -v MODULE` separately for each module. `Graph.log` records the actual imported module headers and the proof-dependency traversal from `Brief824.inv_c_zf`.
* `audit/manifest.json` identifies the 141 new modules and all raw receipt hashes. `audit/new-order.txt` is the checked new-source order. `audit/source-order.tsv` gives a topological order for the entire import closure including object and source hashes. Rows marked `delta` refer to files in this archive. Rows marked `shalunov/math` identify public sources by exact path, immutable revision and Git blob. Other packages are pinned in the manifest and the Lean release is 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* This is a source delta. Original proof dependencies, binaries and prior archives are referenced by pin. The frozen source, object and receipt checks are summarized in `audit/pins.json`. The local scripts record the workspace paths used during verification. New public dependency installation logs are under `donor/install` and `force/install`.
* Extract `check_archive.py` and run `python3 -B check_archive.py PATH_TO_ZIP` for a read-only offline integrity and receipt audit. The script does not invoke Lean.
