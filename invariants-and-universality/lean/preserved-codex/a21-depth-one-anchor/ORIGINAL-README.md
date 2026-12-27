# Depth-one separation on a common cube fiber

This is one finite metric component in the Appendix A.2.1 program. The
endpoint ToralAbC.Symbolic.DepthOne.apart is in src/DAAnchor.lean at
line 56. Its only mathematical hypotheses on arbitrary histories w,v
of length one and actual rows j,k are equality of the first coordinates
of decoded and inequality of seed. The conclusion is the existing
Replacement.Apart on the two actual Rule.name values at true, depth 1,
with length (Rule.angle e 1).q, denominator 16 and lower bound 1/2.

In DARow the cast linked uses height_next and the realized ratio two.
The map decoded applies Saturation.code with the actual realized stage
chart. The value seed is Saturation.anchor for the history and both
coordinates of that very code. Theorem realized_pair gives actual rows
with these properties at every prescribed cube coordinate and every
pair of histories. The histories may be identical.

## Bound and proof route

Write s for (shape 0).N, D for stripes e 0, B for period e, W for
copiesPer e, l for ell e 0, L for scale e = W l. Then q_one gives
q1 = D B L. For arbitrary independently offset in-range crops of
lengths T,U with H = T+U positive, crop_bound gives

    fbar >= 1 - 4/s - (16+6 B)L/(s H) - 2/l - 8/H.

The exact single turn at denominator one gives a fresh marker followed
by l-1 copies of one old letter in each physical block. The proof drops
pairs at absolute multiples of l on either side. The count charged is at
most floor(T/l)+floor(U/l)+4. The common chart and push cancel on every
surviving pair. Expansion.projected identifies its two coarse readings.
For a common flip the proof reverses the order of the matched stream
as well as reflecting both physical coarse supports.

The frozen grid coloring separates the surviving pairs into L streams
strictly increasing in the two absolute floor coordinates. In each
stream, at each occupied stripe pair the ranks differ by rank_inj.
The actual Slide.rate bounds that cell, disjoint coordinate spans
sum within the two covers, and the cell count is bounded by the two
cover lengths divided by B and rounded down separately, plus three.
This gives s m <= 2(C+C')+3 B for a stream of m pairs. Summation
and the fresh loss give match_bound. Applying the bound at an attained
maximum proves crop_bound. The two literal length tests q1 <= 16 T
and q1 <= 16 U imply B L <= 2 H. With s = 256, B >= 256, D >= 4,
l >= 11 and L positive, numeric yields the claimed half.

For different cube actions the cancellation step pair_raw has no such
input. The arbitrary chart does not supply a coordinatewise comparison.
For equal anchors the rank inequality used at paired stripes need not
hold. General OldApart, quotient separation, further depths, Q6 and
the numbered theorem are outside this component.

## Provenance and verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
were used in the retained environment. The two donor import roots are
BRNames and NTNMatch. No donor proof was rebuilt or replayed. The
dependency checks used original local copies and immutable pins.
The earlier 13 Replacement files are listed by exact original identities
in replacement-providers.tsv. The 29 IU, seven Spacer and 15 Nested
providers are recorded in public-providers.tsv with their public pins.
The inherited 12 smooth path selectors are recursive Git pathspecs
with exact filenames and Git blobs. No remote lookup was made.

checks/order records the build order. modules-order records the actual
import order from DAAnchor. The two valid orders of independent modules
can differ. The 4549 sources and 13497 object parts are bound by
providers.tsv and provider-objects.tsv. The local donor manifests in
frozen.sha256 were checked before and after the proof. pins.tsv and
lengths.tsv identify revisions and the exact new source and object
sizes and hashes.

All eleven modules compiled at trust zero with warnings as errors.
Separate leanchecker runs replayed each new module. The independent
named driver imported only Init, BRNames and NTNMatch as its base at
trust zero. It checked for new axioms, sorryAx and name collisions,
replayed all 147 new declarations, and compared types and proof terms
for all 52 named theorems. A separate axiom report covers all 52.
The permitted set is propext, Classical.choice and Quot.sound. The
types receipt records the actual heads. No warning exceptions were used.

SHA256SUMS is the portable file list, excluding the index itself.
The original verified objects remain separately in verified and are
bound by objects.sha256. The receipt index covers final evidence only.
Scratch files and intermediate manifest checks are excluded. The final
table orders the interleaved IUInduction and Spacer imports by observed
ordinal. The provider driver's stdout is modules-order, with empty
stderr in receipts/providers.log. The scripts document the original
checks. Running the build drivers in place would overwrite the originals.
