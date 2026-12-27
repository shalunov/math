# §2.2.3 · Countable representative laws

**Conditional source delta. The numbered corollary remains open.**

The printed corollary and proof are [Least-Supports.tex lines 301–338](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L301-L338), label ls:cor:rnerve, Git blob cc5914632bfe63be2cff27afa98e0d1dbfe70de7. The background is in lines 220–231.

## Results in IU223FO.Path

* countable_lifts, two_lifts and literal_equality compare the product of independent copies with any internal raw sampler family satisfying Lift, and hence two such products. Only the one-coordinate degree marginals must match. Both samplers may change at every coordinate. The two products can have different fair source spaces and different numberings. Every coded event on the full quotient vector is tested. The rawLaw objects themselves agree. These theorems need internal AD, Sections, ZeroOne, actual singleton readers and internally countable index sets.
* arbitrary_joint and joint_eq give both equivalences between equality on all events, the original JointLaw and literal equality of the underlying law objects. raw_zero_one proves that every such product event is full or null. These comparisons concern independent representatives. No general uniqueness principle for arbitrary extensions from finite marginals is assumed.
* selector applies the public internal §8.2.1 selection theorem to a single relation representing the whole output tuple. raw_exists produces an actual family of samplers on fair omega arrays using TapeLaw. This requires the donor's sample_null only at omega with the identity numbering.
* from_readers and from_inputs extend the two original same-model results. They preserve the simultaneous nonempty finite intersection criterion with C defined by Positive, recovery from literal joint law, pair independence in both directions, essential row supports in the input version, and pairwise-to-joint independence. IndependentSamples includes simultaneous existence and the arbitrary representative comparisons. The checked terms bind_readers and bind_inputs take the exact types of the public section and sample transport producers. See receipts/J223Audit.strict at lines 909, 954, 1151, 1208, 1323 and 1367 for the telescopes.

## Why the infinite construction works

J223Closed obtains a positive set closed under agreement on initial whole bands inside any full event. It chooses an internal sequence of cylinder covers of the null complement. If every closed remainder were null, all the covers would hit simultaneously almost surely. Their intersection is null by the shrinking budgets. Each cylinder sees only boundedly many bands by internal induction.

On this positive set every output is stable when its finite supporting rows are fixed and the other sample also satisfies the stability test. To extend a positive section, first retain only points with a positive next section. The projected next degree has positive original marginal. Zero-one and marginal matching therefore supply witnesses for almost every next raw representative. Each needed supporting row is computable from that representative. An internally finite word can hold the corresponding oracle program indices. This gives a countable collection of possible histories even for nonstandard support sizes.

J223Tests proves all extension tests simultaneously by freezing the independent next band and using internal AD. J223Path uses the model's least admissible word iteratively. Every initial segment of the resulting array agrees with a surviving member of the closed set. Closedness and stability give all the requested degrees on that one array. This transports full events. Transporting the complementary event and applying the original product zero-one result gives the converse.

## Remaining joins

The source-only donor [222-sections-ad](https://github.com/shalunov/math/tree/082f722bd84b865e5b8c0d35954bdfde9fcadc5e/invariants-and-universality/lean/preserved-codex/222-sections-ad) is pinned by PORTABLE-SOURCE-ORDER.tsv (Git e8d136295f3656747733dd9c547d9f6a48ed3bd3). IU222SectionsAD.lean has Git 4bae6a5a5b64a2c5aafae31d9119726f35804a8d and recorded object SHA-256 7bc3e0b8415f1f04c4ad0e5426f16d51affaeb24cae56624d8ec2bb7ce7d6c64. Its original named receipts cover sections_of_ad and Dyadic.sample_null. The eight donor objects were absent here. The instruction against rerunning §2.2.2 was respected. The adapter in join/J223Internal.lean passes those two named terms to the verified receivers. **This separate adapter was not compiled or kernel checked in this workspace.** No donor compilation or donor kernel recheck is claimed. Source and original receipt comparisons are recorded separately from the new checks.

After this nominal join the first open mathematical input is IU223FO.ZeroOne M, the original finite-change dichotomy on these dyadic fair events. The input assembly also needs IU222FO.FiniteSlices M and, only when the input is infinite internally, IU222FO.CaptureFor M I. The ambient universe is never used as an AD model. The proof uses the same IU823FO.Model, including its internal program syntax, real arithmetic, coded quotient events and countably indexed families. The scope of arbitrary lifts is the actual typed Lift interface, namely maps from internally countable fair row arrays to representatives, with agreement on every internal one-coordinate degree event. It does not provide a representation theorem for probability spaces outside that interface.

## Source order and custody

This package contains new source, original logs and pin records only. No compiled objects or duplicated prior archives are included. The environment is stock Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The repository Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. This chain uses stock Lean without a Mathlib import.

SOURCE-ORDER.tsv records each path, revision, Git blob, source and object SHA-256 and direct imports. Its first 104 rows are the public dependencies in shalunov/math at their pinned revisions. All 104 object digests matched the donor manifest. Rows 105–119 are the 15 unchanged RN223 modules from the prior private V0, identified below. Rows 120–135 are this delta's 15 checked modules and fresh audit. Rows 136–143 give the eight independently published donor sources and recorded object digests. Row 144 is the explicitly uncompiled nominal client. The final nine rows are outside the checked J223Audit import graph.

* Original source V0 — IU-223-FO-common-lower-conditional.zip, 227789 bytes, 168 members
* Library ID — libfile_fde3_f-bcc4c840fe988191a67359f09f90f07b_fa1034bbb71c8191aec2dd5ca12f91bd
* Backing ID — file_00000000358091f48fc6345c73a9c5ba
* Original SHA-256 — 7ff72697aff0e2998699fa9f189f2d646bd342c44072149c15cfcb1625110a0e
* Original manifest.tsv SHA-256 — 1115ea29f4b3c345f77e050b52c932b837881bbc49a78bd3be6a64a9e8722fc3

All 67 original source and object digests, archive CRCs and prior source-bound strict and kernel logs matched the retained originals. The new checked source order starts with J223Stable importing RN223Scope. J223Selection also imports IU221Product. The stock Lean search path includes this delta's src directory, the public provider modules and the retained RN223 sources and objects. The exact per-module commands are in verify-one.sh and the corresponding original logs in receipts. The 16 new strict runs used trust zero, warnings as errors and disabled automatic implicit variables. Each separate named leanchecker run used the same source and object hashes. The fresh audit checks 140 explicit declarations plus eleven imported ones. Its original output and the extracted verbatim named axiom lines show only propext, Classical.choice and Quot.sound. Explicit mathematical inputs remain hypotheses.

Run `python3 verify.py` without optimization after extraction for an offline integrity check. This reads source and receipts only. SHA256SUMS covers every other file in the delta.
