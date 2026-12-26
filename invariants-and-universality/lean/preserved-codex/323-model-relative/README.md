# Fiber sizes on a previously canonized copy

The new model argument is in src/. The 19 modules in modules.txt total 92,290 bytes. delta.tsv gives the direct imports, sizes, source and object SHA-256 hashes in build order. public-order.tsv lists 16 unmodified public prerequisites by commit, path, Git object and SHA-256. The source of the earlier 15-module conditional ordinary argument is neither a prerequisite nor part of this delta.

## Source and scope

* shalunov/math, 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, invariants-and-universality/Source/Canonical-Equivalences.tex, Git object 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0. The setup is on lines 14–28, 47–52 and 193–257. The corollary and proof are on lines 287–311.
* Public finite algebra at 21b297b0a1a54ae3f0ae92c1385e09e73a115425, CanonicalEquivalences, Git object 6e63b0f42bc9afddbffbb2aefaf56f009c59eca5. Public model at c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32, CohenModel and IU823Sem through IU823Join.
* Lean 4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. env.sh records paths in this workspace.

The endpoint IU323.fiber_sizes_3_2_3 in IU323Exact takes the earlier canonization data IU323.Canonized in IU323Fiber. It applies to each fixed standard finite arity in an externally indexed family, on arbitrary membership models including nonstandard ones. Internal naturals, reals, functions and their graphs use that same model. A single e and a single CE.System compare all tags. Original inputs have distinct rows, with repetitions allowed across compared tuples. Ordered inputs are internal finite graphs, unordered inputs are sets of rows. The two conclusions refer to the pullback set and the image set. The answer y is arbitrary, hence empty fibers are included.

Printed requires an internal bijection with an element of omega, its powerset C, or X consisting of countably infinite subsets of C. It rules out an internal bijection with omega. printedFormula produces a pure-membership formula with parameters for that predicate on arbitrary sets of each model. levelGraphs supplies actual model graphs for both assignments from answers to sets. The statement does not assert a single parameter-free sentence for the entire external family. No global choices in the model are used.

IU323.Nominal.nominalBinding uses CE.eqcanon_of_colorCopy for the nominal Borel family and proves the exact fiber membership test by intersections across tags and arities for its one e. It requires CE.ColorCopy. It does not identify CE.C with an arbitrary model's reals. No unconditional same-copy producer for either interpretation is present, and the public nominal adapter does not yield the protected ordinary cardinal theorem. This is a scoped result.

## Proof map

1. Base, Stream and Codes construct graphs by replacement, perform internal induction on the enumeration and diagonalize against one counted support to get a disjoint tagged pool.
2. Trace and Decode use signed tests of depth n over the countable support. A different family is distinguished by a point for each comparison row. The uniform bound uses no simultaneous row order or enumeration. Tuple and Upper treat genuine ordered graphs by tagging and readback. The fixed support bound uses one enumeration of the tests.
3. Shape and Vary preserve meet closure and use the identity in the same system. Every original nonzero column has an unchanged witness. Even indices of one infinite ambiguous column are varied while all odd indices remain. Other columns are untouched. The recovery argument works after forgetting the order.
4. Few and Bound bound the ambiguous set by a finite union of finite cells, and code rows by internal subsets of that set. Alternatives takes the union of these bounds over the finite family of target shapes and isomorphisms. Size proves internal Cantor–Bernstein. Ordinal constructs actual finite ordinal bijections.
5. Domain and Image build the actual sets by separation and prove transport under e. Fiber connects these to the same family on IU823FO.Real. Exact states both conclusions and the semantic formula. Nominal is a separate import of CanonicalEquivalences.

## Checks

All new source modules produced objects with stock lean -t 0 -DautoImplicit=false -DwarningAsError=true, using only prior imports. The strict final Audit.lean command additionally set -DrelaxedAutoImplicit=false. logs/final-audit.log contains expanded types, 226 axiom queries and the exit status. Only propext, Classical.choice and Quot.sound occur. Classical.choice is in the Lean metatheory.

Stock leanchecker -v named only the new modules, in three invocations. The first six names in modules.txt are recorded in logs/first-kernel.log (process exit 0), then lines 7–17 in logs/later-kernel.log and lines 18–19 in logs/size-kernel.log. These are checks from imports, without --fresh. An earlier leanchecker --help probe was stopped because the executable does not implement a help flag. No protected ordinary source or object was available. No protected result was used as a verification target.

The direct compiler invocation from src/ for module m after its dependencies is
```
lean -t 0 -DautoImplicit=false -DwarningAsError=true -o ../objects/$m.olean $m.lean
```
Every public dependency must precede the modules that import it. The environment here has their exact sources in public/ and their ordinary import objects in objects/.

All selected public provider identities and the 19 source-byte digests are independently matched. The exact invocation/axiom evidence and original named kernel logs are included. There were no separate original per-module compiler stdout logs to publish, and no checks were rerun for publication.
