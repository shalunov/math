# Constructibility · First condensation checkpoint

[Main declarations](src/CondensationStage16410.lean) · [Inferred types and exact axioms](receipts/types-axioms.log) · [Dependency order](source-order.tsv) · [Commands and hashes](receipts/commands.tsv)

All declarations are in `IU16410.Construct.Condense` on the original `IU16410.ZFCModel.{0}`. The public input is [shalunov/math at d56750ba](https://github.com/shalunov/math/tree/d56750bafa70bf493f4d61a6fda7e36075bd5a04/invariants-and-universality/lean/preserved-codex/16410-continuation). This is a fresh proof of an intermediate result for the common GCH supplier.

## Mathematical result

For every infinite cardinal t of M, every internal x ⊆ t, and every transitive set A containing t and x as elements, `hull_image` constructs a set H elementary in A, a set T of auxiliary codes, a graph F collapsing H bijectively onto a transitive set R, and its ordinal trace i. The sets H and T have size at most t. The graph fixes t pointwise, fixes t and x as elements, and carries truth of every formula of the given membership language. The trace consists exactly of the ordinals of R. It admits an internal injection into H, hence into t. The theorem `power_hull` works for every such x using A = P(t) and requires no constructibility premise.

For each membership formula p and x belonging to the constructible class of M, `reflected_collapse` constructs an actual limit level Lₐ containing t and x reflecting p. On this choice of A, the same construction gives a limit ordinal i equal to the image of the hull ordinals below a. It transports p to R with agreement against the class satisfaction predicate for all assignments from H. The choice of level can depend on p. The hull itself is elementary for every formula.

* [CollapseRun](src/CollapseRun16410.lean) proves agreement of downward closed partial graphs by internal foundation on their definable disagreement set. Replacement collects all uniquely determined values. An omitted domain point minimal in the internal complement extends this graph, proving totality.
* [CollapseImage](src/CollapseImage16410.lean) uses relative extensionality to prove injectivity and establishes transitivity, fixation and the ordinal bound. There is no external well-foundedness assertion.
* [SkolemClosure](src/SkolemClosure16410.lean) bounds the internal parameter-free cylinder algebra by the model's ω. Two original set-coded choice functions extend assignments and select counterexamples, with parameters carried in assignments. Internal closure for these binary operations bounds the entire auxiliary set, including codes.
* [SkolemTruth](src/SkolemTruth16410.lean) constructs a code for each formula, proves the finite-prefix property and verifies the Tarski–Vaught argument for the actual membership semantics. The witness closure quantifies over the whole internal algebra.
* [CollapseTruth](src/CollapseTruth16410.lean) proves relative extensionality, satisfaction transfer and ordinal correctness. [CondensationStage](src/CondensationStage16410.lean) combines these results with the actual public reflection orbit and the seed t ∪ {t,x}.

## Remaining proof boundary

The collapse supplies x ∈ R. The step to x ∈ Lᵢ remains open. Proving that R is the literal level Lᵢ requires the hierarchy and definability readback through the collapse. In particular, the public successor operation uses actual sequence sets and a generated cylinder algebra. Their required absoluteness cannot be inferred solely from the elementary embedding of H. The inner hierarchy must also supply constructibility of every x in the selected inner model. The well-orderability input of [the original join](https://github.com/shalunov/math/blob/d56750bafa70bf493f4d61a6fda7e36075bd5a04/invariants-and-universality/lean/preserved-codex/16410-continuation/src/Join16410.lean) remains open. No GCH or numbered theorem is claimed here.

## Verification and identity

The six production files comprise 726 lines, 36 named theorems, eleven definitions and three structures. The six modules and one audit module compiled with Lean 4.35.0, trust zero, warnings as errors and both implicit-creation options disabled. Each has a separately named `leanchecker --verbose` receipt. No previous module was targeted by the checker. The strict and named TSVs give module, source SHA-256, object SHA-256, output SHA-256 and exit code. Empty production compiler logs denote clean success. The audit includes 50 explicit axiom reports and checks all 96 constants, including generated declarations. Six constant reports are empty, one uses propext alone, and 89 use propext, Classical.choice and Quot.sound. No new postulate, unsafe declaration or partial definition is admitted.

[The public input manifest](upstream.tsv) retains the 135 reachable public rows from the two pinned portable source-order parts, in the original order. The revision label “same release” refers to the d56750ba revision above. All selected source and object hashes match. The combined source order gives the full revisions, paths and hashes of the 135 public inputs, six additions and audit. The 2,481 imported modules in the audit include 2,340 external modules. [Pins](receipts/pins.txt) also record the actual public receivers for further work. The public receiver and its earlier check are reference pins only. The recorded compiler and checker commands run from this directory with the output object directory and pinned package roots on LEAN_PATH.

The SHA256SUMS file covers all other files in this checkpoint. The public sources are bound by immutable Git blob and source digest. No private input, model existence assumption, or earlier proof receipt is used as proof.
