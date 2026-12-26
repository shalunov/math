# §2.2.1 One finite head for a whole class

## Scope of the checked result

The exact transitive-model target is discharged. The independent question of entailment in arbitrary pure-membership models is open here. This archive contains the new source delta and verification records. Its base is the unchanged 63,451-byte V0 package, SHA-256 fadc511c34698695290e3274cf926bf0a97a6229c0727a6697a73919409c1cd3.

HeadInternalTransfer.lean L77–91 gives the two checked theorems below, in namespace InternalRHead.

```lean
theorem infinite_capture (Z : TransitiveZF M) (ad : AD M) : InfiniteCapture Z := by
  intro I _ A e a S hS cnt f m
  cases m
  · exact fair_capture ad e a cnt f
  · exact category_capture ad e a cnt f

/-- Least-Supports, corollary rhead, at the supplied transitive
membership model. Each arm chooses its own fixed head and its own
total internal function on the retained degree tuples. -/
theorem ls_cor_rhead (Z : TransitiveZF M) (ad : AD M)
    {J : Type} {B : SortM Z J} (e : Numbering B) (a : Samples B)
    {R₀ : Setoid (R M)} (internal : Internal Z R₀) (cnt : CountableClasses Z R₀)
    (f : Output B internal) :
    Head e a f .fair ∧ Head e a f .category :=
  transfer (infinite_capture Z ad) e a cnt f
```

V1Audit.lean checks the fully quantified first type, both expanded existential conclusions of the second, and the V0 equivalence with the trace on actual joined degrees. Every map in the second theorem has an internal graph. There is no measurability or selection premise for f, no uniform choice of class enumerations, and no extra capture or section premise. The two arms each choose a fixed finite F, a total graph g on the corresponding retained input degrees, and a code w before quantifying over samples.

## Printed proof crosswalk

The reference is [Least-Supports.tex L220–246](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L220-L246), Git blob cc5914632bfe63be2cff27afa98e0d1dbfe70de7. Selection is described in InvariantChoice.tex L143–177 at the same revision, Git blob 2cc034353cd9a50c6549fd7924becdadce71f143.

* **L220–232.** V0 HeadDegrees identifies the degree code of each joined sample via draw_original. V0 HeadTypical uses codes in M for open sets of arrays. The fair certificate has nth level of mass at most 2⁻ⁿ in the actual independent fair product. The residual certificate has dense open levels. Good points escape at least one fair level or belong to every category level. The tests are evaluated on internal arrays. The probability of a code is calculated on the full product, never by restricting Haar to the set of internal points. HeadDenseNumbering, HeadPackingLaw and HeadPackOpen prove the compression, law and open-code transport for an arbitrary internal injection of an infinite list into ω.
* **L233–238.** The result ls_cor_rhead applies V0 transfer. The hypotheses are a transitive membership model with internal AD, a coded countable index and base array, an internal equivalence relation on the model's reals, a separately witnessed internal countability bound for each class, and a total internal quotient-valued map. V0 finite_both uses the entire finite index, including the empty index.
* **L240–242.** V0 classList and Lists give exact equality of the full range with a class. Padding repeats a member of that class. HeadListRelation codes the total relation. HeadTwoSigns pairs the list with its bitwise complement. HeadModelBridge transports the supplied ZF and AD operations to IU821Internal, proving the strategy-code and play compatibility. The fair proof obtains positive_piece on this doubled relation, which makes both values of every listed bit readable on one positive closed piece. HeadBonds proves bonded in both directions, using the full range and disjointness. Equal outputs must give a match somewhere in the second list for the first member of the first list. A match identifies the two entire classes. No ordering is assumed invariant.
* **L242–243, fair.** HeadShiftTree, HeadShiftCost and HeadLowerBound prove uniform_lower by contradiction. Small tests for every possible match would permit an internal sequence of finite shifts freezing successively more rows. The limiting shift changes finitely many bits in each row. A coded escape gives two internal points of the piece with no match, contradicting invariance of the joined degrees. HeadAveraging extends the uniform bound by finite approximations and averages translations of the free rows. HeadPositiveFibres gives a coded positive set of inputs, each with a coded positive set of matching fillers. HeadInternalTransfer.offset_draw removes the finite offset on retained rows, keeping every base tape fixed. The finite set in positive_links precedes both positive quantifiers.
* **L242–243, category.** HeadCategorySide defeats a first-player strategy with a complete list chosen after the input is determined. HeadReading, HeadSeparation, HeadPairedSteps and HeadLocalCapture prove local_agreement. Otherwise one could fuse an internal pair of regular inputs which differ by finitely many bits per row but defeat every match. HeadOpenSections, HeadSpliceSections, HeadLayout and HeadPackedSections transport dense open certificates through the two prefixes and a shared filler. HeadCategoryCapture.category_whole gives equality of cells on a residual set of inputs and residually many fills of the fixed complement.
* **L243–245.** HeadSaturation, HeadFlipCodes and HeadPositive upgrade positive coded witnesses twice by finite changes. Both arms reach V0 whole_class. For good inputs agreeing on the retained degrees, V0 common supplies one internal filler valid for both. V0 splice_draw and of_capture give uniqueness, and graphDescent in HeadDescent extends by a default to a total internally coded graph.

The supporting results game_sides, fair_lists, fair_product_lists, fair_orbit_lists and fair_splice_sections are checked as well. The terminal fair argument uses the more local positive_piece on the doubled graph. The audit separates the terminal dependency closure from the closure of all new declarations.

## First remaining binder for arbitrary models

Use the public IU822Internal notation at [d2ea88ca](https://github.com/shalunov/math/blob/d2ea88cabffc3b2f3ad094d927bb1affed06cfad/invariants-and-universality/lean/preserved-codex/822/IU822FairWhole.lean#L13-L35). The following is the beginning of the stronger target, in that namespace with the first-order notation open. It describes an outstanding obligation.

```text
∀ (D : Type u) [Nonempty D] [L.Structure D], D ⊨ zf → internalAD D →
  ∀ I w e : D, omega w → graph e I w →
    (∀ i j n : D, app e i n → app e j n → i = j) → ...
```

IU822Internal.zf_ad_fairCoin_exists supplies a model-internal fair law for one tape. A model-internal array draw must use interleave and degreeOf at each coordinate, and the product packing, sections, finite changes and head must use that model's omega. In particular a finite head must be witnessed by an internal bijection with some n satisfying nat n. A source of type D with the displayed assumptions cannot generally be supplied to IU823.TransitiveZF. Numbering.num is valued in Lean ℕ, with Finset I for the head. Even an internally finite index may be externally infinite. The two model semantics are therefore not identified by the checked theorem. No arbitrary-model entailment or printed credit is asserted.

## Verification and provenance

* V1modules.tsv lists all 159 project modules in import order, with exact source paths, Git blob hashes, SHA-256 source and object hashes, and direct imports. Public paths are relative to shalunov/math at the revision of each row. The V0 rows refer to the original archive above. V1 rows are the 43 proofs in this delta. No original source, compiled object or duplicate base archive is packaged.
* The 55 prior project providers and 15 V0 proof sources, objects and prior records were hash-checked against V0. The five extra IU823 providers are pinned by V1pins.tsv at 20c85d4946d403a572a096174cfb6f3b859b6839. V1pins821.tsv identifies 41 added providers selected from the import closure of L821Measure at 71352c78ab42e428b256e842d20e8d7b39210fb0, source-order.tsv Git blob 7ad5ac3074c65d73d015255b071a075a408297f2. The shared providers were reused. Dependency build logs are included. There are no imports of the ambient WholeRHead or IUPrintedFiniteSupport871 modules.
* V1verification.txt records toolchain and package pins, command forms and hashes. V1checks.tsv binds each strict and targeted independent kernel result to its source and object hashes. V1kernel.tsv is the original per-target kernel record. Each named stock check used leanchecker -v on that one new module. An earlier invocation asking leanchecker for help started activity without a target and was stopped. Its work is unknown and no result from it is counted.
* V1Audit.lean and logs/V1audit.txt record type checks, axiom lists and named dependencies. The audit checked all 500 new constants, including generated ones, with a three-axiom allowlist. It rejects the specified ambient AD dependencies and checks 49 direct edges. SHA256SUMS verifies every other archive member.
