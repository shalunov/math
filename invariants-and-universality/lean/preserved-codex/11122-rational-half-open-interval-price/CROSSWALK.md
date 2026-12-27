# §11.12.2 · Price of a rational half-open interval

IU11122.open_cover_cost_le_rational_interval in src/IU11122RationalIntervalPrice.lean at line 19 proves G(A) ⊆ ν(A) on the original V for the literal signed-cut event (a/D,(a+h)/D]. Its parameters are the existing BinaryPushforward and RationalOpenPrices, internal a, h, D with positive denominator and a+h ≤ D, and the membership test for A. The proof derives measurability and inclusion in U. At line 31 IU11122.rational_interval_price uses the checked lower bound to obtain G(A) = ν(A) = μ(t), with Weight h D on G(A) and t the actual preimage. The event and its preimage are empty exactly at width zero. A excludes zero and contains one exactly when a < D and a+h = D.

## Argument

1. IU11122SingleOpenCharge lines 14 and 48 build the internal list with any covering entry i first, followed by openPad. Its decoded event map uses make_event_list. The internal Totals graph equals the empty cut at zero and ν(H(i)) at every nonzero index. A common PriceTest witness must belong to this charge.
2. IU11122IntervalSlack lines 14 and 34 show that when q lies outside the weight cut and q < r = u/v, the strict comparison h/D < r holds even if h = 0. Below the top endpoint use k = v+1, M = Dk, L = ak, W = hk+1. The left fraction is unchanged and the right one increases by 1/M while L+W ≤ M. The internal inequality hv+1 ≤ uD gives Wv < uM.
3. IU11122IntervalOpenCodes lines 15, 34 and 51 establish membership in the domain of G and supply an actual entry in K. The old upper endpoint witnesses the strict open test. Signed-cut downward closure and duplicate_plus put the decoded open event inside the wider half-open event.
4. IU11122IntervalOpenBounds lines 17, 33 and 57 use measure_mono and rational_interval_pullback on the widened event. For a+h = D the open entry (a/D,2) has exactly the original preimage because P.unit excludes the threshold at 1 on every F value in the original domain. Both push identities use this same preimage. This branch uses no mass formula above 1.
5. IU11122RationalIntervalPrice identifies any input A by extensionality with the event supplied by rational_interval_pullback, applies the price test and combines the two cut inclusions.

This result concerns only this interval family. General Borel equality, regularity, external comparison, ground agreement, preservation and the numbered lemma remain outside its scope.

## Source and verification

The immediate predecessor manifest has SHA-256 945143040928e999bf793d592abad3e9d176baa5531733646a886598cbf81ddf. Its two source blobs match shalunov/math db0cc7a2d8f2b16c00469f1e5d625326a0c1d31e at invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-lower-bound/src/. The rational pullback uses IU11122RationalPushforward Git f4849e42dd41ffe3c623fdb8646674f4ba9cf1c6. The cost graph uses IU11122RationalCoverCost Git 6a5631119b86c04017e2c5f2383dc9fb2d7ec2fe.

receipt/inputs.tsv binds all 288 frozen providers by path, commit, source and object. receipt/order.txt lists 285 reachable frozen providers and five new modules. receipt/new.tsv records the new sources, objects and imports. Strict checks use Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, trust zero, fatal warnings, both implicit options disabled and kernel checking enabled. Each module has an independent named leanchecker receipt. The three audits bind the final object and original stdin. All twelve exported theorems report only propext, Classical.choice and Quot.sound.

The portable archive includes the original receipt/manifest.tsv and INDEX/members.tsv for the portable originals. All compiled object identities are retained in the receipts. Compiled files, frozen predecessor source bytes and stock caches are omitted.
