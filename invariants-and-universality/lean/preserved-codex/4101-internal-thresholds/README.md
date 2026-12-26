# §4.10.1 · Cardinal thresholds · V0

**Status** — checked conditional proof and independent internal constructions. The whole printed result is open. No other run supplies any of the hypotheses by implication.

## Printed target

[Theorem tf:threshold, setup and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/transfinite.tex#L2128-L2177), blob fc454b516fbc30a9249f198e884834b05e649cd6. See also lines 30–65, 705–717 and 765–790 in that file.

In ZF + AD with the printed real codes, for every 0 < b ≤ a < ω₁ and every set Z, every function Q_a → Z has a fiber admitting an injection of Q_b if and only if Q_t has no injection into Z. Here t is the least j ≤ a with j + b > a, equivalently d_a(j) < b. Q₀ is a singleton. One Borel self-reduction on raw representatives must canonize the equality kernels of a whole well-ordered family of arbitrary maps on the diagram quotient.

## What the source checks

The endpoint is IU4101.conditional_4_10_1 in src/IU4101Result.lean. Its elaborated type is in checks/endpoint.txt. Definitions of the two conclusions and remaining hypotheses are printed in checks/named.log. The binder for the common-kernel producer includes the second clause. No proof of that producer is claimed here.

- Transport, Tower, Insert and Mono give internal separation and replacement for classes, graph descent, actual tower equivalence by foundation on a definable set of bad levels, positive quotient graphs, the singleton row, the first strict step, and internal monotonicity. Successor coding uses constant enumerations. Limit coding edits one actual ladder coordinate. The needed inhabitance is derived in Interval.
- Borel, Reverse and Evaluation construct the full relation of all representatives of the assigned class, with no simultaneous choice. A continuous selector on a dense Gδ and a coded range recoding yield a coded reduction. A code consists of three actual subsets of model ω × ω, with well-founded union and negation gates. Evaluation and uniqueness use the model's own separation and foundation. The one added open substitution is formed as a single internal matrix.
- Canon, Fibers, Interval and Threshold descend the common raw map to an injection of Q_a. The canonized equality kernel gives an injection of Q_j into Z. Attainment supplies a class whose image lies in one actual fiber. In the opposite direction projection is built from the existing interval upper lemma at the empty prefix. Composition with an injection Q_t → Z gives a single graph. The bound is proved separately for each fiber, including empty fibers. Comparing tails uses the public tail lemmas, and a separated set of cuts gives the least threshold.
- Initial and Rows prove upward membership of the copied code rows and absoluteness of the output equivalence on those rows. The larger model compares the internally copied tables by foundation. Transfer and Reflect prove the downward direction needed for emptiness of the two failure tests for a fixed code, given a compatible initial membership embedding and a common countable dictionary of levels and conflicts. The smaller model evaluates its own circuit and builds its own graph by replacement. No external well-foundedness or standardness of ω is required.
- Pinned defines the remaining fixed-code choice-model tests. IU4101.testsOrCircuit gives the precise alternative without assuming a relative choice universe or Friedman–Stanley obstruction. A failure produces a specific reverse circuit at the actual positive residual rank. For every compatible pinned realization that circuit passes both tests. The independent theorem IU4101.reflectReduction constructs its inner graph.

## Remaining obligations

1. Instantiate the printed raw address-tree space, ranks, countable bases and the quotient presentation. Supply IU4103.PrefixGeometry and IU4101.Attained for these actual ranks. IU4101.Presentation expresses the comparison needed of the presentation and by itself does not define the original raw space.
2. The separately owned same-model common-kernel construction is required at every internal ordinal index. The singleton use and quotient transport here do not prove that construction.
3. Supply the actual generic continuous selection and single-diagram Borel range recoding at the chosen charts, as specified in LocalLifts. These hypotheses concern total internal relations and dense Gδ sets. No regularity condition is imposed on f.
4. Supply RelativeTests. Construct a compatible relative choice universe with the fixed height, ladder, circuit, cylinder dictionary and raw comparisons, and prove the actual internal lower-classification obstruction there. A Pin specifies exact data required of such an inclusion. Neither an instance of the relative constructible universe nor the internal Friedman–Stanley theorem has been constructed here. The transfer argument proves the relevant direction for the stated code format. It is not a general L[p] absoluteness library.

## Recheck

Use stock Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and Python 3. This is an Init-only closure. From this directory run these commands in order.

    sha256sum -c contents.sha256
    python3 checks/public.py
    bash checks/build.sh
    bash checks/check.sh

The public base is shalunov/math@28ac933f555c53418085573cb69302ed132ea0ac under invariants-and-universality/lean/preserved-codex/4103-ordinal-ad/. The downloader checks Git blob, byte length and SHA-256 and never replaces an existing file. Alternatively place the 13 unchanged public files listed in base.txt under base/. Release checksum file blob 0370cd4e36ffdb1d127eea94d3b99bb447cc81c9 and manifest blob 95e29670daaf7ca84891704332b4a31c77e87e1e. IU4103Internal uses the verified 40-character Git identity 82dad84f5d1b5d828f58e6ce2145f469e8ec4d9e. The supplied shorthand was missing one c. The ordinary external Borel proofs are not imports.

The two identity tables give Git blob, SHA-256, bytes and name in dependency order. The log files record the checks on this version. The 17 changed modules were replayed separately by leanchecker and leanchecker-paranoid. The optional lean4lean binary rejected the olean header on a probe of IU4101Result. No lean4lean verification is claimed. All named declarations passed the standard-axiom allowlist.

### Public-source handoff

The included `checks/public-base.tsv` binds all 13 original donor sources to the existing public §4.10.3 package. The proof remains conditional on exact PrefixGeometry and Attained, with the further same-model common-kernel, selector and relative L[p] producers explicit.

All Lean files retain their original bytes; no new compiler or kernel replay was run for this release.
