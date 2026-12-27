# Smooth twisted families on a fixed area torus

This is one scoped geometric result. It does not prove Appendix A.2.1 or give numbered coverage.

The checked head is `ToralAbC.smooth_tree_family` in `src/IUTreeFamily.lean`. Its full type appears in `receipts/axioms.log`. Use the twelve files in `src` as modules at a single Lean import root, in the order listed in `checks/order`. All local dependencies are included.

## Scope

* The carrier is the product of two copies of AddCircle 1 with the product of their volume measures. The area normalization is proved. An equivariant pair of mutually inverse smooth plane lifts descends to a torus homeomorphism, preserving area in both directions.
* The external data consist of tolerances and a finite preword rule. The numerical parameters are shared across codes at each stage. Letters may depend on the first n+1 input bits. The rule may use the prior list of (k, l, new row count) triples. The initial angle is a reduced nonnegative rational. The column count is 2^(n+2) q C with C divisible by the square of the old row count. The new row count is even and a multiple of the old one. Each row has each old letter equally often. No conjugator, convergence bound, or limiting smooth map is supplied by the rule. The input types have explicit inhabitance proofs.
* The finite fiber cardinality proof builds a permutation realizing the prescribed row labels. Smooth shear commutators implement the four-case horizontal twist on inner rectangles, and corner three-cycles together with an even-height column rotation generate all the untwisted permutations. The construction proves exact within-cell coordinates on every sheet. The kernel tolerance is the smaller of the supplied value and one quarter.
* The proof chooses l last across all finite prefixes, with arbitrary lower bounds and divisibility, using reduced rational conjugated rotations. Bounds in recursive Fréchet operator norms are simultaneous for the forward and inverse lifts through order n + ceil(8 / ε_n), each at most ε_n / 16 per increment. The limit proof derives all higher derivatives by uniform convergence, proves inverse identities and preservation of area, and provides summable tails. Smooth continuity uses the uniform derivative topology on the chosen lifts. The geometric-series gauge also uses those lifts, without minimizing over deck shifts.
* The input trees are prefix-closed Boolean membership functions on finite lists of naturals with a node at each length. Their membership-bit enumeration is continuous and injective. Equal initial segments give equal stages and a smooth gauge bound strictly below ε_n for the limits. No claim of injectivity of the resulting diffeomorphism family is made.

## Remaining mathematics

The first missing step is a particular tree-dependent symbolic construction with the required joint letter statistics and separation estimates, including compatibility with the parameter choices above. Balance alone does not imply those properties. No proof of shift-law isomorphism, product ergodicity, inverse-conjugacy dichotomy, two-component square-root reduction, or weak Polish group analytic upper bound is included.

## Sources

* Invariants and Universality, Appendix A.2.1, label new:app:thornton43, statement and proof at https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-appendix.tex#L245-L301 (blob 9723d891f3365099084ad9d24dfa64a6b5ee5531).
* Philipp Kunde, Anti-classification results for weakly mixing diffeomorphisms, https://arxiv.org/html/2303.12900v2 and DOI 10.1007/s00208-024-02890-0. See equations (4.2) through (4.5), (4.11), (4.14) through (4.17), (4.29), (4.34) through (4.40), Proposition 36, Proposition 41, Remark 42, Theorem 43 and Lemma 44. The shear realization here is an independent argument. No result from that paper is a Lean axiom.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 were used. The eight package pins are those in the Mathlib revision's lake-manifest.json. The source of every imported module is identified by provider and relative path in the import environment order in `providers.tsv`. See `pins.tsv` for the revisions. Lean paths are relative to the distribution's src/lean directory. Mathlib and its packages use their own repository roots. The delta paths are relative to src.

The receipts cover clean compilation with trust zero and warnings treated as errors, a source scan, a separate leanchecker replay of every module, a combined kernel replay over only the stock imports, and separate axiom queries. The combined replay verifies the target was absent in the base, rejects added axioms and direct sorryAx uses, and compares the replayed theorem's type and proof. This uses Lean's own kernel. The generated .olean files are excluded. Their hashes in the replay log identify this run.

For verification from a clean extraction with the pinned toolchain on PATH and stock dependency .olean roots on LEAN_PATH, use `bash checks/reproduce.sh`. It only writes compiler output into a fresh verified directory. The manifest of the source delta is `source.sha256`. The independent receipt manifest is `receipts.sha256`.
