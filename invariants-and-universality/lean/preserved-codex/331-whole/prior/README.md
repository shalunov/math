# §3.3.1 Universal colors, same-host projection

Status is checked partial. No whole numbered claim. No change to the book.

## Source and verification

Read shalunov/math at the revisions and Git blobs in public-pins.tsv. The manuscript item is ce:thm:palette in Canonical-Equivalences.tex, L380–432, with the two readings at L15–27 and the independent producer at L54–76.

The seven normal sources in src/ are in dependency order in modules.tsv. Only IU331SameHost.lean is new in this handoff. Public toolchain, Mathlib, package and every source identity are in receipts/same331/sources.txt. Each source was checked against the module-order list emitted by importing the new module. Old manifest paths and all transcript bytes are retained in their original form. Within the archive, the seven local Lean sources are flattened to src/ and the old directory keys are preserved under receipts/. No old object is required in the delivery itself. The original compiled objects were consumed in the warm project. No earlier Lean source was compiled for this delta.

The new module was compiled with Lean 4.35.0 trust level 0, autoImplicit and relaxedAutoImplicit off, warnings as errors, and debug.skipKernelTC false. The two named kernel passes and the axiom run cover IU331SameHost. See receipts/same331/{compiler,kernel,axioms}.txt. A separate attempt to query leanchecker help was stopped because that version treats --help as an untargeted invocation. It reported no module targets. No result from that invocation is used. Earlier object and source hashes are unchanged.

## Crosswalk and scope

* L390–407. The bounded-rank HC reader, its root-inclusive graphs, the internal reader and the ZFC receiver are reused unchanged.
* L409–415. SameHost.observation provides exactly the unary observation on the padded Option carrier, with a measurable lift on the full ambient product. SameHost.readable extends the representative-fiber test to the same product and excludes all invalid coordinates. SameHost.copyLift transports the very same injection and its actual padded lift back to the prior Boolean-tagged carrier, including empty and finite ranges. The local Option measurable structure is the sum-comap used in IU311FiniteSymbols.
* L415–419. SameHost.meets_eq, shapes and ordinalInput identify finite meets in both directions with the earlier arbitrary intersections. SameHost.unary recovers the literal intersection support, variation and rich labels from the pieces and every_infinite fields of one actual unary law. No existence of any upstream bank is postulated by these conversions.
* Internal L409–419. Inside.truth_data produces a single graph of ordinal flags on the model's well-ordered family of relations. Inside.fork realizes an inclusion fork and an incomparable fourth set by model-internal enumerations. Inside.alternative and unary_of_simultaneous eliminate the independent unary premise. The empty list and the second selected list use the existing Simultaneous M input in the same model. Inside.same_model binds both old consumers, proving ordered and orbit coverage, equivariance and simultaneous factorization under that input and the actual elementary closure assumptions. The arbitrary internal injections have graphs in M. Ordered lifts of symmetric tests give the unordered result via Answers.
* L422–431. The existing Universal.reflected_zfc consumes UnaryProjection and gives a common invariant Borel hull for both families of factor equations. No fifteen-rule or §3.3.2 result is claimed.

## First remaining attachment

At the public coverage pin IU311LiteralOrdinary.printed_3_1_1_ZFC is present at L253. The exact source hash in the original published assembly ledger is cabea728b066284299b034d396ef7a9d1f3679d8bbf333c4941e553fa1884a7d. Its .olean and upstream objects are absent on this import graph. The published source and receipts do not provide a compiled import. The no-rerun constraint precludes rebuilding the unchanged published dependency closure. No replacement producer was created. Public comparison pins in public-pins.tsv are distinguished from actual imports in the module manifest.

The next ordinary binding needs both IU311LiteralOrdinary and IU331SameHost in one Lean environment. Apply the former's printed theorem to the countable natural-valued family with readable, one Unit-indexed observation of arity one from observation, and the actual corresponding list. Use the resulting single e throughout. Its borel witness goes to copyLift, shapes to shapes, ordinals to ordinalInput, and unary at Sum.inl () to SameHost.unary on g composed with e via pieces and every_infinite. The target is the old Universal.UnaryProjection, then the unchanged Universal.reflected_zfc. This nominal bind has not been compiled.

For the internal reading Chart's actual simultaneous producer and its semantic attachment to Closed M, Has M number and Simultaneous M remain. The checked transitive-set statement is not an interpretation theorem for arbitrary possibly nonstandard models of ZF+AD. No ambient AD is assumed. The same_model proof cannot establish that missing interpretation or the producer.
