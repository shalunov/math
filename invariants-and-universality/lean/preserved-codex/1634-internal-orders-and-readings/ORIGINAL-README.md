# Internal orders and ordinary readings for §16.3.4

This is partial work on the [LMSW corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3279-L3310). The corollary occupies lines 3279–3289, the proof 3290–3310. The nearby locked-row lemma begins after it. No numbered result or consistency theorem is claimed here.

The entry module is [InternalReadings1634](src/InternalReadings1634.lean). All new declarations are under `IU1634.Internal`. See the [scope and axiom log](receipt/AuditInternal1634.compiler.log) for fully elaborated interfaces, including the earlier Boolean results. [InternalSystems1634](src/InternalSystems1634.lean) constructs the orders and names. [ArithmeticTransport1634](src/ArithmeticTransport1634.lean) identifies the missing first arithmetic step.

## Ground and scope

The ground is a transitive set `M : ZFSet.{u}`. [Ground](src/InternalScale1634.lean) specifies the public `MixedBV.Ground.Relative.GroundZF M` fragment with its separation scheme, true omega and its internal infinitude, internal GCH at every infinite initial ordinal and the first uncountable limit cardinal l. It is a hypothesis on an appropriate ground. No existence, definability of the constructible universe, or implication from Con(ZFC) to the existence of a transitive set model is asserted. The common consistency construction remains separate.

`Ground.levels` obtains the three successive initial ordinals a, b, c above omega and the successor t of l, together with the four actual power-size witnesses. The injection witnessing a small domain or fibre belongs to M. All carriers and order relations have codes in M, in the literal `IUActualGroundForcing.InternalForcing M` interface. All displayed generic claims use `Generic P G`, `val P G`, and `extension P G` for that very order. Generic filters are parameters. The proofs neither postulate nor manufacture generics.

The earlier [forcing comparison](https://github.com/shalunov/math/blob/20ba16cae93478f347fd2330900ad6e127cbdc76/invariants-and-universality/lean/preserved-codex/1634-forcing/src/LMSW561634.lean) enters unchanged by import. Its `GCH₀` concerns ambient small cardinals. This package does not use it to infer GCH or forcing conclusions in M. The previous `IU1634.External.lmsw56` and its receipts were left untouched. The audited declarations here concern actual set-coded analogues. An interpretation of the full ambient comparison theorem inside M is still required.

## Checked statements

| Files in order.txt | Content |
| --- | --- |
| 1–12 | Ground-coded products, Separation, hereditary set names, evaluation, and total Cohen functions. `m3_exists` constructs the countable partial map order from t to two and its product with finite maps on c × omega. `first_stages_read` proves both projections generic and both full names equal to their factor valuations. The full extension has an injection from c into its own power set of omega. |
| 13–20 | The two locked tiers have separate domains, old intersection constraints and fibre bounds b and a. The lower relation lies within the upper one. The short support graph order uses the proper-prefix tests of the supplied incidence sets. Its ground off-diagonal name reads a simple graph. `Above.reread` lifts any such reading to a continuation. |
| 21–25 | The finite record order uses bits, positive cylinders, negative square points, earlier-record witnesses and the mismatch required for simultaneous instructions. `decision_exists` obtains a relation of forced entries for **every** ground name. `Decision.read` identifies it with actual membership at every pair and label in the intermediate generic extension. `IsPair.above` proves projection and lifting through this order. |
| 26–33 | Density supplies a total bit matrix separating every pair of old labels. An internal injection into the extension reals follows. A ground name reads the generic positive cylinder entries. `form_function` constructs a set-coded function on the full square of the extension reals with nth bit the nth stage test. `tests_fsigma` gives each bit-one set as an explicit countable union of closed sets in the product of the induced Cantor topologies. `real_faithful` checks that this coding separates the actual reals. `excluded` shows a negative instruction witnesses the associated closed piece on its labelled rows. |
| 34–35 | `internal_orders` uses the same locked order for both paths and the same Add order for the two Cohen alternatives. The plain order is Add × Q. The middle order is graph × Add. The other continuation uses the decided record order on that same graph. `common_graph` gives literal equality whenever the intermediate projections agree. `continuation_read` assembles the ordinary readings under one filter. |
| 36–39 | Internal Cantor–Schröder–Bernstein by Separation, exact all-name reductions of successor and continuum assertions, and four actual projected function graphs. `first_faces` verifies 123, 023, 013, 012 in that order and proves all four graphs belong to M and the product extension. |

## Open gates

For `B : Ground M l`, `v : Levels M l a b c t`, `D : FirstStages M a c t`, `G : Set D.full.Conditions` and `g : Generic D.full G`, [first_arithmetic](src/ArithmeticTransport1634.lean) proves an equivalence. The first missing implication is to prove its right side from these inputs. Already its first conjunct requires ruling out a collapse by **every** hereditary name.

```text
NoCollapse D.full G a
  = ∀ i ∈ a, ∀ σ ∈ M, HereditaryName D.full σ →
      ¬ MixedBV.Ground.Injects a i (val D.full G σ)
```

The next conjuncts require the same result at b and c and `RealIndex D.full G c`, an actual name indexing all extension reals injectively by c. The proved lower bound and the four coordinate graphs do not prove U(ω₃,3). The internal closed forcing, preservation, low-cardinal face construction and transfer to all guests still need proof.

For the comparisons, the incidence sets O,H, table name τ and roster r are general inputs to the order constructors. There is no hypothesis that any of them wins. One must construct the downward signed gates and station tests of §16.3.5 in the ground and prove the required graph properties, supply a winning table and enumerating roster on this graph, and prove the complete trace, bundling and guest argument. The stage-bit function has no established universality. `common_graph` is a compatibility theorem for generics with equal projection. It does not give a simultaneous generic existence theorem. The two negative assertions, including the intermediate rectangular restriction, and all three displays still require proof. The `Remaining` predicate in [InternalReadings1634](src/InternalReadings1634.lean) explicitly retains the second power equality. It occurs only in proved characterizations.

## Evidence and replay

* [manifest.tsv](manifest.tsv) lists all 858 reachable non-stock inputs in owner order and the 40 new files in dependency order. The last file audits the other 39. Source Git object IDs, SHA-256 hashes, immediate imports and input object digests are included. [order.txt](order.txt) lists only the delta.
* [pins.tsv](pins.tsv) records the exact print, coverage snapshot, original owner manifests and port recipe. The two 1634-forcing manifest pieces concatenate byte for byte to owner-forcing.tsv. The 609 reachable forcing objects are unchanged. The relative ground inputs add 247 public modules and two generated Mathlib compatibility modules. Shared modules appear once. The pinned port recipe [flatten.py](flatten.py) uses the existing PSet definitions from ActualSecondSignedDTwo. [mathlib-ports.tsv](mathlib-ports.tsv) identifies both original and generated sources. The generated sources are included verbatim under zfc.
* [verify.py](verify.py) adapts the local verification driver used for the public forcing package. It checks pins, source bytes, graph closure, input object hashes and the forbidden-token scan. It then invokes Lean once and leanchecker by module name in a separate process for every delta file. [checks.tsv](receipt/checks.tsv) binds compiler and replay status to each delta source and object. The empty compiler logs for proof modules indicate silent success. The [per-declaration axiom audit](receipt/axioms.tsv) allows only propext, Classical.choice and Quot.sound.
* The verification driver expects checked inputs. The first library root must be a prepared Mathlib overlay with the generated ZFC files and sibling Mathlib modules from the same pinned build. The other input roots contain the exact checked .olean files in the manifest. The driver stages verified imports and a new output library. It never compiles an earlier proof. Use the Lean and Mathlib versions in [toolchain.txt](receipt/toolchain.txt). With those roots available, the invocation is

```sh
python3 verify.py MATH_REPO MATHLIB_REPO NEW_OUTPUT ZFC_OVERLAY GROUND_LIB FORCING_LIB FORCING_INPUT
```

The proof depot contains normal Lean source, ordered immutable references and receipts. It does not include the machine-specific compiled libraries. The file tree can be checked independently with `sha256sum -c SHA256SUMS` from its root.
