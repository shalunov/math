# Finite replacement across old-word boundaries

This checkpoint contributes one component to the route toward Appendix A.2.1
of Invariants and Universality. The reference is Gerber and Kunde,
arXiv 2109.06086, Lemma 14, as used for the circular words in Lemmas 88
and 89. The application to the twisting operator concerns the spacer and
replacement steps preceding the estimates of Kunde, arXiv 2303.12900v2,
Lemma 62. No paper is assumed as a Lean fact.

## Result and hypotheses

All new declarations are in ToralAbC.Symbolic.Replacement. Import BRNames.
The lower bounds use the exact Spacer.Match, best and fbar.

* BRReplace.lean, replace_blocks, line 59. Let xs and ys be finite lists of
  occurrences from two types. A Bank assigns a physical word of the same
  positive integer length L to each occurrence. The maps a and b assign
  opaque labels in one common type. Separated requires that for each
  differing pair of supplied labels, every contiguous pair of old crops
  of lengths s and t with L ≤ s R and L ≤ t R has fbar at least α. The
  integer tests avoid rounding. For R ≥ 2 and 0 < α < 1/7 the distance of
  the two physical concatenations is strictly greater than α times the
  preword distance minus 1/R. Either or both prewords may be empty.
* BRTwist.lean, Input.twist_replace, line 69. Each supplied old word has
  length q. For two independent in-range crops of lengths t and u the
  complete old occurrences give projected prewords. The correction after
  replacement is 1/R plus penalty q l t u plus 8q/(t+u), where the frozen
  penalty is 2(A(t)+A(u))/(t+u) and A(t)=(floor(t/(lq))+2)q. No boundary
  alignment is required. This proof uses a single application of the
  frozen deletion bound for the two kinds of discarded positions together.
* BRNames.lean, name_replacement, line 74. For two actual decorated names
  from Rule.name at n+1, take q=(angle e n).q and l=ell e n. The offsets
  and lengths are independently bounded by the true next denominator.
  With t ≥ A(t)+2q and u ≥ A(u)+2q both projected words are nonempty.
  Their distance multiplied by α, less 1/R + 2/l + 16q/(t+u), is strictly
  below the fbar of the actual crops. The separate via_cores theorem at
  line 58 composes through stageCore and the original name_loss_real,
  and charges the two partial ends against the combined core length.

## Proof outline

BRGrid, BRBank and BRSpan divide the two matched position indices by L.
The occupied cells are the image of the paired quotients. Their monotone
chain injects by coordinate sum into Fin (n+m-1). The first and last
matched indices in a cell determine the minimal projected intervals.
Different cells have disjoint projected intervals on both sides. In each
cell a genuine match of the original letters is reindexed into those
intervals. The slice_old theorem identifies those two slices as contiguous
old-word crops, with offsets and size bounds.

BRColor and BRMass assign colors in increasing order of the original
matching indices. At each pair all earlier row or column conflicts lie in
one row or one column. Otherwise two earlier cells would cross. Including
the current pair, the row or column has at most L positions by an explicit
injection into the length-L interval. An unused Fin L color exists. Every
color class gives two strictly increasing preword embeddings with equal
labels. Hence the total equal-label mass is bounded by L times best.

BRDeficit uses |C|+|D|-2|K| as the deficit. A ratio at least 4/3 gives a
deficit of at least one seventh of the span sum. Long-long spans use the
given local fbar bound. In all remaining short cases the combined span is
at most 7L/(3R). BRAccount and BRReplace sum the cell estimates, accounting
for unused positions by the nonnegative coefficient 1-α. The resulting
error is bounded by 7α/(3R), strictly less than 1/R.

BRBodies proves that deletion of fresh spacers turns any displaced crop
into one contiguous interval in the flattened list of bodies. The cursor
counts retained positions before the crop. BRPhysical enumerates the
literal twist in turn, stripe, column and copy order, retaining each
occurrence separately. Input.physical identifies its concatenation with
the bodies of Spacer.sequence. BRTrim selects the exact half-open interval
of fully contained old occurrences. The total trimmed length on each side
is strictly less than 2q. BRNames uses the unchanged FSNames.input_lengths
and stage_twist results on the true labels old e n w j i.

## Remaining input

OldApart is explicit. It concerns all required long substrings of the
actual previous decorated names, whenever the chosen old labels differ.
Identity labels can be (history,row), or one can supply quotient labels
with their own proved separation. No separation follows merely from
inequality of rows. Passing to the full next-stage estimate would also
require distance estimates for the two projected prewords in the relevant
substitution cases. This work supplies neither that induction nor the
quotient construction, weak mixing, inverse classification or a numbered
book theorem.

## Provenance

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The sole non-stock import root of the new declarations is the retained
FSNames. Its frozen seven-module source manifest is
a07a7bfe8e6d27a6ed3cfcf79ed67ff322b1a6330e050010cc09e5d6b54e199e.
The top FSNames.lean Git blob is cd286b69636d4998d3387284445d2d804e2cd05d.
The earlier IUDecoration.lean Git blob is 255e5863d6ce5918621d88cecdc1b3626dd346ba
at e2b1da130e2b93a155780124c37f78d1544f482e. Public paths and exact Git
blobs are preserved in public-providers.tsv. For 12 smooth providers the
original table uses recursive path selectors under the public directory.
No remote lookup was made. The seven retained Spacer providers have their
own exact identities in spacer-providers.tsv. No earlier proof or binary
is part of this source checkpoint.

checks/order gives the new build order. modules-order is the observed
order in the environment imported from BRNames. providers.tsv records
all source identities in that order and provider-objects.tsv records the
corresponding object parts. pins.tsv fixes revisions. lengths.tsv binds
each new source and its original binary by byte count and digest.

The 13 modules were compiled at trust zero with warnings as errors and
separately replayed with leanchecker. The named replay driver imports only
Init and FSNames into its trust-zero base, checks for collisions, new
axioms and sorryAx, replays the 246 new declarations and compares type
and proof for all 77 named theorems. The independent axiom driver reports
each theorem. No warning exceptions were used. The module order driver
sent standard output to modules-order and standard error to the empty
receipts/providers.log. The original logs are indexed in receipts.sha256.

Use sha256sum -c SHA256SUMS for the portable checkpoint. In this workspace
the original compiled files are retained separately in verified, indexed
by objects.sha256. Development objects and queries in dev are excluded.
The build and audit drivers document the original runs. Running the build
drivers in this directory would overwrite custody outputs.
