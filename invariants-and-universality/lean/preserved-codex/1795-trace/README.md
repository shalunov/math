# §17.9.5 — Ordinary face numbers from a generic fragment

**Scope: conditional reduction and checked obstruction.** This component does not establish the full extension theorem; see the [complete theorem](../1795-whole-one-guest/README.md). The last proof module is `TraceArrays1795`. The last check is `TraceArrayAudit1795`. All declarations in this scope are in `IU1795` or `IU1795.Client`.

## Pinned inputs

* [Printed lemma and theorem, including proofs](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5689-L5802). The theorem starts at 5721. See `receipts/print.tsv`.
* [Public generic donor](https://github.com/shalunov/math/blob/25a08127b880ccd394e519f2bf9a79f6ecb13a41/invariants-and-universality/lean/preserved-codex/1794-generic/src/IUPrintedMissingFaceTables1794.lean#L146), blob `9e36b98b3f684e9df7d0325311dce4c12b229fbc`. The scope of `IU1794.Extension.missing_face_tables_17_9_4` is the named quotient of a generic ground fragment. Its kernel receipt checks that scope.
* The [original guest receiver](https://github.com/shalunov/math/blob/25a08127b880ccd394e519f2bf9a79f6ecb13a41/invariants-and-universality/lean/preserved-codex/1795-scoped/src/Printed1795.lean) and [ordinary assembly](https://github.com/shalunov/math/blob/25a08127b880ccd394e519f2bf9a79f6ecb13a41/invariants-and-universality/lean/preserved-codex/1795-ordinary/src/Assembly1795.lean) are unchanged. The five ordinary modules, their 35 theorems and 11 definitions, and ExactClient1795 are preserved. The reference client was compared by hash and its literal guest telescope used to check the new clients. It is outside the import closure.

## What checks on the same M and G

Write k = size M κ and t = size M θ, where size counts the trace of the checked ordinal. All model fields and all arities use one generic G on M.

1. `realizedPower`, `realSize` and `powerSize` count sets represented by owned names using extensionality, rosters and the donor's actual quotient bijections. The answers are k for reals and size M (2 ^ κ) for subsets of the label ordinal. `traceContinuumLe` gives k ≤ 𝔠 without any fullness assumption.
2. `reading_iff` identifies the exact supported labeling in `OrdinaryRep`. `upper` covers every represented table. `omitListed` gives one table missed by a whole represented short list when labels have graphs. `Segments.index` embeds every smaller external index type into a traced proper initial segment. This step alone does not put a decoder array into the fragment.
3. `powersFromConstants` reads one specified output bit at one input from constant decoder arrays of length κ. The resulting W-name represents an arbitrary subset of the traced label ordinal. Constant outputs also represent arbitrary external reals. `graphOfPower` constructs a W-name from a coded graph in this power object, proves functionality on owned names, and identifies each `Raw.read`. `labelsFromPower` applies this construction to tagged faces. The label and power hypotheses of the intermediate `Slice.inputs` have thus been eliminated in the final reduction.
4. `prepare` chooses finite index types D n in the ground model for all n ≥ 2. `arrayBridge` on those witnesses needs only `∀ n, BankGraphs G κ (D n)` in addition to the donor data. This asks for an owned array of decoder graphs for any ordinary rules on the trace of a proper segment of the index ordinal, with matching evaluations. It mentions no omission, minimum, continuum equality or guest. Under this condition the theorem proves k = 𝔠, size M (2 ^ κ) = 2 ^ k, `IU179.FaceNumbers k t` and `IU179.Ordinary1795 k t`. It also proves that constant-array availability fails on countable fragments.
5. `arrays1795` attaches this reduction to each scoped branch. It retains GCH with κ = ℵ_(ω₁), θ = ℵ_ω and the general strong limit singular κ of uncountable cofinality μ with θ = beth_ω(μ) in the ground model. It retains the public transfer count and internal continuum condition in the general Boolean case, and the projected Cohen specialization. The two club conditions can be intersected, and the reduction applies to the very same G chosen by the donor. No external strict inequality t < k is inferred from internal strictness.
6. `IU1795.Client.arrayLiteral` invokes `IU179.printedOfFaceNumbers` with the derived inputs. It accepts the entire host family at once with fewer than 2 ^ k members, weight at most k, Hausdorff and metrizable or having an invariant base. The full Boolean, every prime exponent, and every real p > 2 Banach clauses include the required size and completeness conditions, the displayed norm inequality, uniform convexity, and omission for every host by the single witness in each clause.

## The missing implication

The donor's `FullPower` quantifies over the quotient world. Its ordinary decoder lists, target tables and shared labelings still carry name requirements. The inference from this to arbitrary external arrays of rules is false in the supplied club semantics.

* `missingBinaryBank` exhibits the failure even for arrays of constant rules with only the empty and full represented reals as outputs. This concerns the array in its given order.
* Independently of array representation, `oneDecoder` and `traceMinimum` give the attained unrestricted minimum one on countable axes for every infinite label cardinal. `Slice.splitMinima` applies this to the same traced axes at every arity, coexisting with the internal lower bound.
* `twoCarriers` gives actual countable projected Cohen witnesses above any countable parameters. The original ground axes do give `IU179.FaceNumbers κ θ` but 𝔠 < κ there. Both traced cardinals are ℵ₀. Neither k nor 𝔠 can give the desired ordinary minimum at that traced size bound.
* `noEventualBridge` rules out even a club-eventual ambient inference to any a = 𝔠 with `IU179.FaceNumbers a t` on those projected filters. `boundary1795` specializes this to both Cohen branches. This diagnoses the external interpretation of the scoped donor. It leaves the printed statement about actual forcing extensions untouched.

A whole proof needs an interpretation of the ordinary constructions *inside* a full extension, including the domains of quantification over subsets, functions and host families there. No such interpretation is asserted, and no separate general forcing truth theorem is introduced.

## Source and evidence

`source-order.tsv` is a topological order of every reachable project source for `TraceArrayAudit1795`, with direct imports, immutable paths, Git blobs and SHA-256. The 82 public rows refer to shalunov/math at `25a08127b880ccd394e519f2bf9a79f6ecb13a41`. The remaining 14 rows point to files in this bundle. External dependencies are Mathlib and Aesop from `receipts/versions.log`. `delta.tsv` identifies all 63 proof theorems, 21 definitions, four abbreviations, two structures and three client theorems by source line.

The build staged each module at its flat import name with this directory ahead of the pinned Mathlib environment in LEAN_PATH. 53 warm dependencies had matching source hashes. The other 29 dependencies were staged from public sources and compiled to obtain missing objects. The public proofs and their prior kernel receipts were left intact. For each new module M the commands were

```sh
lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o M.olean M.lean
leanchecker --verbose M
```

All 14 strict and all 14 named kernel checks exited 0. These are individual named checks with imported objects, without a fresh transitive rebuild. `receipts/compiled.tsv` binds modules, source hashes, exits and log hashes. `receipts/axioms.tsv` indexes 96 reports, covering the 93 new declarations and three imported endpoints. The only axioms appearing are propext, Classical.choice and Quot.sound. The full audit logs contain the printed types. `receipts/imports.tsv` and `receipts/preserved.tsv` record input identities.

Run `python3 verify.py` after extraction to check integrity, order, closure and receipt consistency without invoking Lean. Optionally pass the path of a local shalunov/math Git repository containing the two pins for read-only blob verification.
