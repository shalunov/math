# Rational interval law for the binary pushforward

This is a scoped calculation for Geometry-of-Measure-Extensions.tex, §11.12.2, geo:l:random, manuscript Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. All arithmetic takes place on IU11121.ProductSpace.N V in the given IU16410.ZFCModel.{0}. The same BinaryPushforward P supplies the fair product, the signed cuts S, the generated signed rational-ray sigma algebra c, the evaluation graph F and the probability ν.

## Results

- IU11122.rational_half_open in src/IU11122RationalInterval.lean at line 36 gives a measurable event in c for every internal a,h,D with 0 < D and a+h ≤ D. Its exact membership test is membership in S, membership of plusQ a D in the cut and nonmembership of plusQ (a+h) D in the cut. The probability value satisfies Weight h D. This is the event (a/D,(a+h)/D].
- IU11122.rational_interval_pullback in src/IU11122RationalPushforward.lean at line 17 gives the actual preimage under the original F and both identical cut masses. The event and its preimage are each empty exactly for h = 0. Every zero cut is excluded. The principal signed cut at one is included exactly when a < D and a+h = D. IU11122.binary_rational_intervals at line 55 instantiates a single product and probability for all such triples using binary_dyadic_pushforward.
- IU11122.rational_closed_lower in src/IU11122RationalRayMass.lean at line 63 gives the original ClosedLower with its measurable preimage, probability equality and Weight a D. The zero and one masses are explicit in rational_ray_ends at line 71.

## Proof

IU11122DyadicInterpolation uses the actual grid index of a Weight cut at the lower fraction A/B. If A/B < C/D ≤ 1, the internal level 2*(B*D) has width M > 2*(B*D) by Dyadic.growth. The grid index k obeys k*B ≤ A*M ≤ (k+1)*B. The cross-multiplied gap of at least one puts (k+2)/M strictly between the fractions. The ray inclusion uses SignedCut downward closure and duplicate_plus at equality.

IU11122RationalRayMass compares the original ClosedLower events with P.cumulative by measure_mono. No member of the probability cut exceeds the endpoint, since such a member is below one and an intervening dyadic would exclude it. Roundedness then gives strict inequality for every member. For the converse, interpolate above the tested positive fraction and below the endpoint.

IU11122RationalInterval forms the measurable set difference of nested lower rays. The native finite-additivity clause and weight_add give sums with equal first operand and total. The cancellation lemma at line 14 uses both sum_grid estimates at every positive internal mesh and small_eq with error 2+1 in both directions.

No external real identification, open-cover infimum, general measure result, agreement, thinning, preservation, Lusin theorem or numbered credit follows here.

## Verification

The 254 public inputs retain the commit, upstream path and hashes from the original binary inventory. The 20 BinaryPushforward inputs are pinned to the original local source and object records in original-workspace/binary. Their commit field is empty pending publication. The original binary manifest SHA-256 is adfbd7c3e3e59ba497ff8de35be8acd5e87609dcbf6d244a4238ce2e17442402. Its 268-module order has SHA-256 3dcbed34a4694d2d62e7e1b06ce23e7ca0a275dfaad76bbec300b28cf3bf2bd9. The top input Git blob is 896bbdbcdb0f425f7a6b7c070112a7e4bb20d44c.

The 272 reachable modules are listed in receipt/order.txt. Six other frozen inputs are marked outside that closure. The four new modules follow modules.txt. Each received a trust-zero Lean 4.35.0 check with warnings fatal, both implicit options off and kernel checking enabled, then a separate named leanchecker run. Mathlib is pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679. The expanded audit covers ten theorems and uses only propext, Classical.choice and Quot.sound. The original source, object, provider and audit hashes are in receipt/. The manifest excludes itself. The exact source and portable verification records can travel without compiled objects or preceding sources.
