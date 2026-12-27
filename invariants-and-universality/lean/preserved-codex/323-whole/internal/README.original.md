# Corollary 3.2.3, fiber sizes on one copy

## Checked internal theorem

The primary endpoint is Fiber323.printed_3_2_3_internal in src/IU323Classified.lean. Given any IU823FO.Model, its own AD, an internally well-ordered index set and the original model objects for arities, ordered indices and maps, it obtains a single copy e for the entire family. It retains CE321.Copy, the forward classification, converse and finite rules. On that very e, every index and every set answer have the two IU323.Printed conclusions for the pullback and the actual image fiber. These assert a model bijection with some model finite ordinal, with C or with X and rule out a model bijection with omega.

The proof eliminates CE321.eqcanon_internal and applies the unchanged Fiber323.fiber_sizes_3_2_3 to its e and its classification. The published theorem uses CE321.ordinal_projection_311. There is no projection, canonization or cardinality premise in this endpoint. The nominal version eliminates arity normalization for the original natural-valued graph and gives the two ordered and unordered branches explicitly. No external Nat bound applies. Fiber323.realized_fibers_3_2_3 realizes the roster assertion as a membership formula at the selected copy.

The second endpoint Fiber323.fiber_graphs_via_whole_311 in src/IU323FromWhole.lean uses IU311Internal.ordinal_via_printed from the full printed §3.1.1 proof, CE321.Bridge.of_owner and the original Fiber323.fromProjection. It also supplies the two internal graphs taking answers in any model set Y to their fibers. This is a second derivation. Each derivation uses one e throughout its conclusions.

## Scope of the ordinary companion

The preflight checked the original public IU323.Nominal.nominalBinding at its own nominal types. It is a level membership and equality characterization conditional on CE.ColorCopy and BorelMixed. It does not assert the ordinary cardinal alternatives or exclusion of countably infinite fibers. The earlier IU323.fiber_sizes_3_2_3 is itself model-relative. No separate protected ordinary proof was accessed, reconstructed or used. An exact ordinary cardinal theorem for the original CE pullback and image on the same classified copy remains unverified here. This packet establishes the internal ZF+AD reading. It does not certify both readings together.

## Immutable inputs

All repository paths refer to shalunov/math under invariants-and-universality.

* Manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Source/Canonical-Equivalences.tex, blob 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0. The statement and proof are at lines 287–311, label ce:thm:trichotomy. The setup appears at lines 14–28, 47–60 and 193–257.
* Main and coverage at 082f722bd84b865e5b8c0d35954bdfde9fcadc5e, lean/Recent-coverage.md blob 1a5c67cd0941a1ad832272c54c6060526f9b3d5f. The same commit supplies lean/preserved-codex/321-internal-complete/proof/adapt/src/CECanonical321.lean, blob a55e6849878e83620e444a7d712c7be06208a704. pins/order321.tsv is the complete original PORTABLE-SOURCE-ORDER.tsv at blob 7f0e432674d10984620cefb97381bf77f9259a8e.
* Commit 41776896e71fedcda531005ac34bccfd65a515f4 supplies lean/preserved-codex/311-whole/src/IU311Whole.lean, blob f3008b079ef3e81e7b66bab75e7ea4962563f5ee. pins/order311.tsv is its original pins/source-order.tsv at blob b604c03073d44a042078d689b498198a8c37da40.
* The unchanged local Fiber323 input is included under fiber323/ with its original delta, hashes, README and receipts. Its earlier dependency note is historical. The new binding closes that internal projection requirement. Its prior-323 source references resolve at the public paths given in its manifests. F323Exact.lean has SHA-256 dace576b383b032df6093748ec1f9937def5eefd7024acec6568f60a9c9646ed.

## Order and verification

Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The unified pins/public-order.tsv records the 201 public proof inputs in dependency order, followed by the preflight-only IU323Nominal. Each row has an immutable path, revision, Git blob, SHA-256, direct imports and local object hash. For the private inputs follow fiber323/delta.tsv and then the root delta.tsv. No private compiled binary is needed. The dependency graph to the second endpoint includes 215 project modules, including the two new ones.

Before the proof, 143 missing public import objects were built from their exact sources. The other imports were reused. The 149 objects reachable from CECanonical321 matched its published object hashes. All 144 sources reachable from IU311Whole matched its original source manifest. pins/required.tsv records this bounded dependency set. logs/imports.tsv gives commands, object and diagnostic hashes and exit statuses. logs/imports/ retains nonempty compiler output. Unlisted empty outputs have the SHA-256 of zero bytes. Preflight.lean and logs/preflight.log record the resolved types and proof boundary.

The two new modules total 4,704 bytes and 100 lines. The strict invocations ran from src/ with the object directory, dependency objects and pinned Mathlib on LEAN_PATH. For each m in modules.txt the command was

```
lean -t 0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../objects/$m.olean $m.lean
```

The corresponding logs/*.strict contain the captured output and exit status. The independent checks from the root were

```
lean -t 0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean
leanchecker -v IU323Classified IU323FromWhole
```

logs/axioms.log contains the expanded statements and all five axiom queries. Each reported only propext, Classical.choice and Quot.sound. The latter choice principle is in the Lean metatheory. logs/kernel.log records the two named new modules and exit zero. No earlier module was a kernel replay target. SHA256SUMS covers every other archive member.
