# §10.8.1 · Nonuniversality of equality of generic extensions

[Theorem and proof, lines 6–65](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-main-random.tex#L6-L65) in *Invariants and Universality* carry the label `new:rand:all`. The TeX blob is `407a7c8caa40765519f93417a85f9d04fcb486b2`.

The root module is [IUAll1081](src/IUAll1081.lean). Its theorem `IU1081.section_10_8_1` proves both assertions for one list fixed before the ground and forcing. In the public membership language its type is

```lean
∀ {M : ZFSet.{0}} (P : InternalForcing M),
  M.IsTransitive →
  (∀ σ ∈ fixedZFC1081, σ.Realize M []) →
  (Countable (↥M) → ¬ WeaklyUniversal P) ∧
  (Countable (GroundPower P) → ¬ WeaklyUniversal P)
```

[The expanded check](audit/Endpoint.lean) replaces the second cardinality hypothesis with countability of `{z : ZFSet.{0} // z ∈ M ∧ z ⊆ P.carrier}`. It unfolds the weak reduction into a measurable map to actual generics, countable fibers and equality of extensions for every related pair. The compiler checked this type against the root by definitional equality. See [the output](receipts/endpoint.log) at lines 326–344. The forcing can be any internal set preorder, including the internal random forcing of the question.

## Proof map

TeX lines refer to the pinned file above. Unqualified names in this table belong to `IU1081`.

| Lines | Formal content |
|---|---|
| 6–15 | [CBER, Generics, E, Reduces, WeaklyUniversal and turing](src/IUAllRead.lean#L26-L51) use the subspace of actual generic filters and the public valuation extension. The obstruction is the full Turing relation on Cantor space. |
| 17–26 | [Models and the fixed list](src/IUAll1081.lean#L21-L63) and [no_turing_reduction, new_rand_all, new_rand_all_countable, section_10_8_1](src/IUAll1081.lean#L107-L129) give the two assertions. The narrower case uses the inclusion of ground subsets into the ground. |
| 29 | [finite_case](src/IUAllRead.lean#L53-L61) rules out countable fibers by atomlessness on Cantor space, also when there are no generics. |
| 29–31 | [hartogs_of_sentences](src/IUAllHartogs.lean) well-orders the internal power set. A diagonal subset bounds the least ordinal admitting no ground injection into the carrier. [CodedType and code_omission](src/IUAllOmit.lean#L44-L111) number this exact ordinal externally and identify both the marked domain and every edge. |
| 32–35 | [decisions](src/IUAllDecide.lean) uses a name for the actual enumeration. The generic meets a ground dense set deciding whether another value is possible. [maximal_of_bounded](src/IUAllAntichain.lean) and [blocks](src/IUAllBlocks.lean) construct a single internal array of maximal antichains on all natural indices, allowing a condition with no possible value below it. [chain_condition, antichain_bound and preserved](src/IUAllPreserve.lean) show that the positive entries give at most the internal carrier size. |
| 30, 35, 43 | [square_of_sentences](src/IUAllSquare.lean) supplies both internal injections, P × P into P and ω × P into P. [Inj](src/IUAllInj.lean) reads a relation on its specified rectangle. Its restriction to that rectangle is a function graph by bounded Separation. The square proof ranks pairs by maximum coordinate and then lexicographically, with ground rank graphs constructed by ordinal induction. |
| 35–36 | [collapse_ops and omitted](src/IUAll1081.lean#L75-L105) use the public generic valuation recursion. If the code belonged to the extension, the actual recursion graph there would be the collapse graph of the chosen ordinal. That graph enumerates the ordinal in the extension, contradicting preservation. |
| 38–47 | [countable_tables](src/IUAllOmit.lean#L20-L42) injects the ground tables into the ground power set. [countable_readers](src/IUAllRead.lean#L64-L82) uses `same_extension_reader` and the total measurable relational images of `IUGroundRead`. The same family works at every pair of generics. |
| 49–55 | [successful](src/IUAllRead.lean#L124-L173) applies `IU1071Corrected.printed_finite_readout_10_7_1` to the numbered observation after interleaving. It uses the physical arithmetic shift and mask degree laws, with one label. The chosen two roots have equal extensions. |
| 55–60 | [parameters](src/IUAllDecode.lean#L22-L27) puts two actual finite tuples in the ground. [position and checkAt_iff](src/IUAllRecords.lean#L86-L131) identify the lead, unary delimiter and shifted condition lookup. [output_eq, next_mem and step_iff](src/IUAllRecords.lean#L161-L277) check the relational image on arbitrary intermediate subsets. |
| 60–65 | [iterate and read_graph](src/IUAllIteration.lean) use the extension's internal power set and bounded Separation to collect a sequence of relations on record pairs. [Physical.internal and reduction_hits](src/IUAllDecode.lean#L44-L117) verify the initial XOR and each 64-way vote, then read all bits from the one graph at the two roots. Only the finite data enter the extension calculation. |

## Membership sentences

[The 46 numbered sentences](receipts/sentences.tsv) are generated from the actual syntax by [Sentences.lean](audit/Sentences.lean). The closedness proof is `fixedZFC1081_closed`. Angle brackets denote the relational Kuratowski-pair abbreviation. In `IUMembership`, both `Term.Denotes` and `Formula.Realize` quantify over the model even for the witnesses introduced by this abbreviation.

The list uses Infinity (1), Pairing (3), Union (4), Power Set (5) and Choice in the equivalent ordinal enumeration form (15). It takes seven functional Replacement instances (7–10, 17, 30 and 46), one Collection instance (40) and 33 Separation instances. Collection is used in the ZFC presentation with Collection, to gather partial collapse certificates. These classifications describe the formulas. The formal proof checks the syntax, satisfactions used and resulting constructions. There is no existence hypothesis for a countable transitive model.

| Numbers | Purpose |
|---|---|
| 1–14 | Extract ω and the public clauses for names, atomic forcing and ground membership tables. |
| 15 | Bijection with an ordinal. The cardinal and square arguments use the same sentence. |
| 16 | Separate the positive atomic tests for a fixed name, with carrier, order, ordinal, index set, name and bound all quantified. |
| 17–22 | Move names and prepare arithmetic tables. |
| 23–26 | Construct basic sets and the internal power set in the extension. |
| 27–37 | Form bounded events and slices for ground and extension Separation. |
| 38–46 | Build the marked predecessor table and generic collapse certificates. |

## Verification and source pins

The original isolated strict build accepted the 17 new exact modules and bound all 83 exact public providers. All new modules also passed named kernel replay. The independent fresh kernel checked 23 proof roots with their transitive dependencies. The reachable axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`. See the [nominal source-order and SHA manifest](receipts/modules.tsv), [public provider locations and Git blobs](receipts/public-blobs.tsv), [expanded endpoint](receipts/endpoint.log), [strict receipt with verification paths elided](receipts/strict-public.log), [named receipt](receipts/named.log), and [fresh-kernel receipt](receipts/fresh.log). The original strict log SHA-256 is `2db891e100361839f4989613603d91a8724ab654d2d437a19ac2ea26956f322f`. All source files are unchanged. Large machine-specific inventories and binaries are not published; no checks were rerun for publication.

The 83 providers are 66 exact existing modules from `82903b205a993e1e8a71ee65e5aea1df28e53111` and 17 from `109106462002c994ec83910e5de2da654e3cef9e`. They are not duplicated. The original verification used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No opaque workspace dependency is required.

For a fresh replay, use local Git objects for both immutable public revisions (one checkout can contain both), a built pinned Mathlib checkout, and the pinned stock Lean tools on PATH. Run `sha256sum -c SHA256SUMS`, source `audit/env.sh "$MATHLIB"` in Bash, then run `python3 audit/strict.py --checkout "$CHECKOUT" --fixed-checkout "$CHECKOUT" "$WORK"` with a fresh work directory. Source the environment again with `source audit/env.sh "$MATHLIB" "$WORK"`. The saved original replay drivers are `bash audit/named.sh` and `bash audit/replay.sh "$WORK/export"`. The source manifest determines the exact order; the compiler, proof source, and receipts are separate. 
