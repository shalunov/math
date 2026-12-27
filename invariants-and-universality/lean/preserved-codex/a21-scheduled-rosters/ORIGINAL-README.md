# One scheduled finite transition

Import SWScheduled. The two endpoints in src/SWScheduled.lean are
ToralAbC.Nested.Scheduled.Stage.aligned_words at line 12 and
ToralAbC.Nested.Scheduled.Stage.scheduled_words at line 40.

## Inputs and layout

The numerical theorem accepts n, r, u, a real Angle a, a positive row
count s with s.val = Scale.rows n r, u = r or u = r+1, and a positive J₀.
The new width is u+1. The generic Stage accepts the two row casts, an even
new radix, p ≥ 2 and a finite injection of each new digit into L old digits.
SWScale supplies these inputs with the actual Scale.rows_dvd, Scale.p (n+1)
and L = 4 * Scale.E (n+1). Positional expansion gives the embedding and
both row equivalences. actual_old and actual_new link them to Graded.numerical.

Write M = s.val, D = Twist.blocks n a.q, J = D * J₀.val and N = 2 * p².
The choice c = J₀.val * (N * L * M²) gives exactly D * c physical columns.
SWGrid and SWPositions identify the flat time order, including the native
stripe split, by explicit Fin product equivalences. Each group has N blocks
of L * M * M columns. SWWindow proves the two p-block boundaries and the
central test for every actual column. Each region has every code slot.

## Reads and counts

SWTranslation through SWAligned implement cyclic digit translations
conjugated by the old roster. The last two indices enumerate the old
letter and repeat it M times. SWWords uses the resulting permutation to
prove balance in Slots and give the native Words.instruction read. At
fixed schedule the letters ignore the Bits history. The auxiliary lower
bound is zero and the divisor is one. No scheduling across histories is
asserted.

SWProduct and SWCenter compare aligned projected column lists for all
inherited prefixes, including the empty prefix, and central column lists
in original time order. At birth the final old coordinate reads new
coordinate r centrally and the spare coordinate u in either margin.
At unchanged width it reads coordinate r everywhere. SWRecover gives
full row injectivity in both cases.

SWFibers and SWPositions count realized observations through the retained
graded quotient maps. For the new radix B the inherited prefix at t has
B^(u+1-t) actual rows. Refinement from t to v ≤ r has B^(v-t) observed
lists per class. Each top inherited observation has B central lists.
Each central list supports B full lists at birth and one at unchanged
width. These are finite aligned comparisons only.

This component leaves the frozen book and two earlier configured entries
unchanged. It makes no claim of E3 or unique reading, displaced crop
separation, cyclic stripe joint distribution, kernel tuples, A7 or A8,
all-depth Q6, a variable-history Book, weak mixing, conjugacy or the
numbered Appendix A.2.1 result.

## Provenance and checks

All 60 retained application donors were authenticated before and after
the checks. Their identities are in carried-providers.tsv in import order.
The 48 published providers are pinned to shalunov/math revisions
e2b1da130e2b93a155780124c37f78d1544f482e and
1202e0b7727c81a67ca4be2a1928f6b282210830. The 12 retained Graded providers
are pinned by the Graded SHA256SUMS digest
df980af73c17891d7839c773de116f60b4a1ee12278dabbbead82a2efe6a3878.
The original 4534 source and 13482 object records form byte-identical
prefixes of providers.tsv and provider-objects.tsv. pins.tsv includes
Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

The 13 new modules in checks/order have 924 lines and 34976 bytes.
lengths.tsv gives Git blobs, sizes and SHA-256 identities. Compiler logs
record Lean trust zero with warnings fatal and no exceptions. Each new
module also has a separate leanchecker replay. NamedReplay imports Init
and GRRoster at trust zero, replays 207 new declarations together and
compares all 81 named theorem types and proof terms. The 81 axiom reports
use only propext, Classical.choice and Quot.sound. No old provider was
rebuilt or replayed. The original verification inputs and receipts are in
checks, env.sh and receipts. The portable set is SHA256SUMS plus all files
listed in it. Run sha256sum -c SHA256SUMS from this directory for a portable
byte check. Local dev and verified directories are excluded. The object
hash records identify locally retained compiled files.
