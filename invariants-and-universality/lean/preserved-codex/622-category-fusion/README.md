# Internal category and simultaneous Cantor omission for §6.2.2

This is a checked partial result for [A common omitted family](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L150-L193).
The declaration IU622.printed_qomit_6_2_2 is not in this component; see the [complete theorem](../621-622-whole/README.md).
The strongest joint omission statement is IU622F.same_restrictions in IU622Cardinal.lean.
The only extra category input to that statement is the well-ordered union law shown below.
The cardinality argument is separate and requires the actual product bijections.

## What the source proves

All the new declarations use the IU622F namespace. The objects, games, and induction
take place in an arbitrary IU823FO.Model. In particular the index type N M may have
nonstandard elements. Theorems about all its elements do not use induction on Lean Nat.

* IU622Correspondence keeps membership, ordinals, omega, and the entire domain.
  The graph reader interprets application. Theorems maps_eq, graph_code,
  real_cantor, cantor_real and agree_bits identify the existing graphs,
  Cantor functions, real codes and prefix tests. The ZF schemes are the
  original first-order ones. The model assumes no internal axiom of choice.
* IU622Dense, IU622Tree, IU622Embedding and IU622Mycielski give a single
  internally coded continuous injection for all the tests. The construction
  extends both children at each level and chooses the least finite table of
  extensions satisfying all tasks below a proved bound. Task monotonicity
  preserves successes. The bound covers every distinct assignment of the
  m+1 positions for m and test index j at most the level. The proof of
  separated gives one internal level separating any given injective tuple.
  Level zero is included, and m=0 tests a single last real.
* IU622Omission splits the resulting copy using the original split_copy.
  It appends the last member of K to the distinct witnesses in P.
  The original Data.all_restrictions uses finite_witnesses to recover arbitrary
  tuples including repetitions and length zero. The argument applies
  full_tagged_family to exclude the entire restriction D_K at once.
* IU622CodeChoice derives simultaneous real-code selection for a definable
  family with arbitrary set parameters from the natural games of ordinary
  IU823FO.AD. An internal strategy supplies the codes. IU622Arity uses
  separation to turn this selection into a single internal table. The proof
  does not require dependent choice on reals or definability of the given
  ordinal family of maps.
* IU622Board, IU622Response, IU622Horizontal and IU622KU prove the finite
  product category facts needed for this application. category_case gives
  internal meagerness or a relatively comeager basic box for each incident
  relation. Its proof constructs the dense open code from a winning strategy.
  In the second case one horizontal point serves all vertical prefixes.
  The vertical construction avoids the actual countable section by its
  injection into omega. countable_KU therefore produces an internal real
  witnessing meagerness under AD alone. This is the local Baire category
  alternative used here, without a hypothesis of regularity.
* four_unions applies the same well-ordered union law to the actual internal
  surjection, tag, length and map-index stages in Data.wellordered_aggregation.
  common_omission treats each mode. IU622Joint merges the two codes using a
  flag in the internal test index and uses one split for both families.
* IU622Compact and IU622Perfect prove that each Cantor copy is nonempty,
  closed and has no isolated points in the model. A deterministic branch
  through the prefixes with arbitrarily good approximations proves closedness.
  IU622Cardinal identifies the restrictions for equal row and relation data.
  It constructs the graph of a tag-preserving bijection by separation from
  two bijections to a common product. cardinal_transfer records exactly the
  positivity condition for the omitted family.

## Printed quantifiers and outstanding inputs

The two families H and L in same_restrictions have arbitrary, possibly different
internal ordinal lengths. Their domain data have the same ordinal of rows and
the same relation graph, and their Cantor domains agree by extensionality.
Each Omission contains the two continuous Cantor copies, disjointness,
the exact restrictions S' and T, and a universal statement over the family
index i, the internal natural n and every internal function a from n to S'.
For H every point of K misses the least transitive set containing the output
as an element. For L every point of K misses the output class after discarding
its tag, and the tagged output is outside T. These assertions are independent
of the cardinality clause.

1. **§6.1.1.** The outstanding category theorem has the following target,
   written with the namespaces open and universe u implicit in the prose.

```lean
∀ {M : IU823FO.Model.{u}} {C : M.obj}, IU823FO.AD M →
  IU622F.CantorDomain M C → IU622F.OrderedUnions M C
```

   OrderedUnions quantifies over every internal m and actual internal
   well-order W on I, function F from I to the power set of B and range R
   of F. The restriction of each F(i) to the chart of pairs (x,y), where
   x maps m to C and y belongs to C, has an internal real code of dense
   open tests avoiding it. The required result gives such a code for
   the restriction of the union of R. The law is generic and contains
   no tuple family, perfect copy or omission conclusion. It has been
   applied here, not established. Its exact expansion appears in the audit.

2. **§6.2.1.** The same-model AD+ and the genuine equivalent conditions
   of [the preceding theorem](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L97-L124)
   must yield the actual tag-preserving bijections of condition (iv)
   on C, P and K. The exact pointwise types for L and the resulting S', T are

```lean
IU622F.ToProduct M L.κ L.C L.D
IU622F.ToProduct M L.κ L.C S'
L.κ ≠ M.empty → IU622F.ToProduct M L.κ L.C T
```

   ToProduct requires a set containing precisely the ordered pairs in
   κ × C and an internal bijection preserving the first coordinate.
   The actual perfectness certificates are cantor_perfect and copy_perfect.
   Given these product graphs, cardinal_transfer yields internal Equinum
   between S' and D and, for positive κ, between T and D. There is no
   asserted AD+ discharge or substitute for the §6.2.1 equivalence here.

## Sources and verification

The delta has 16 proof modules and IU622FusionAudit.lean, totaling 94,274
UTF-8 bytes with final line feeds. manifest.json records paths relative to
https://github.com/shalunov/math, immutable revisions, Git blob IDs, byte
counts, SHA-256 hashes, direct imports and the complete order. It also
records the imported object hashes and the hash of check.py.

* The original 15-source package and its 98 theorem audits are unchanged.
  Its SHA-256 is 4effaf399d6fd1f2a4dd166e3c207a3ffda6f1aab0bb19efd47bbfec464a8e8e.
  Its [public receipt](https://github.com/shalunov/math/blob/d2ea88cabffc3b2f3ad094d927bb1affed06cfad/invariants-and-universality/lean/preserved-codex/622-internal/receipts.json)
  has the identical source manifest. Fourteen objects including CohenModel
  are imported. The original audit module is unused.
* The additional public imports are the 17 modules IU823Sem through
  IU823Runs from [the pinned order](https://github.com/shalunov/math/blob/c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32/invariants-and-universality/lean/preserved-codex/823/source-order.tsv).
  IU823Sem has Git blob cbe1f725be043e444e5f16257b3625948aee1e46.
  The stock Lean import in IU823Tac comes from the compiler distribution.
  There are no Mathlib imports. The project pin is
  56a005855ea17e0b0958f73ec801ae140b0a1679.
* The compiler is stock Lean 4.35.0, commit
  eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The command
  `python3 -B check.py PRIOR PUBLIC` uses the existing flat source and object
  directories PRIOR for the original package including its receipts.json
  and PUBLIC for the 17 pinned public source and object files.
  It verifies both dependency inventories before creating the clean build.
  It never recompiles or kernel-replays those imports.
* receipts.json binds the manifest to all raw commands, input where relevant,
  output, error streams and statuses. All 36 commands exited 0. The 17
  compilations used `--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`.
  The 17 independent named stock leanchecker invocations replayed the new
  modules. A separate fresh Lean process imported IU622Cardinal and produced
  byte-identical audit output. The 141 distinct new theorem bodies each have
  an axiom report. One is axiom-free and 140 use only propext,
  Classical.choice and Quot.sound. The fresh import does not perform
  transitive replay of earlier work.

All 31 imported source identities match public main: 14 actually loaded providers from the earlier package or stock source, and 17 additional public modules. The original proof and source manifest are unchanged; publication did not rerun verification.
