# §11.12.2 · Total Borel symbol projections

The result covers the real-code symbol projection step in geo:l:random, Geometry-of-Measure-Extensions.tex lines 1381–1382, manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

## Endpoint

IU11122.symbol_projections in src/IU11122SymbolProjections.lean line 23 takes the exact Slots, the signed-cut carrier identification, RealChart, PairReader and a default in S. It gives the actual map space K of all maps S → S, one internal graph F from omega to K, and for every internal n both measurability on S with beta and SymbolValues. The latter includes a measurable validity guard, a unique raw row on every x in S, the two output cases, and exact agreement with the nth entry of M(H(x)) whenever H(x) belongs to Y.

IU11122.zero_symbol_projections at line 50 constructs the default as the signed zero cut using the checked inverse at one half. IU11122.projection_on_code at line 64 uses the original CodeFor. IU11122.symbol_chart_projections at line 73 recovers N(i)(n) at the chart value Z(i) for every input i of the actual SymbolChart and every n. No measurability of Y or agreement hypothesis is used.

## Proof map

1. IU11122SymbolRow lines 14–82. The row consists of q in the exact pool Q with tag-one address π(1,ρ(n,q)) in H(x). RowFormula verifies actual graph entries. Separation on Q and extensionality give a unique row. Typed input identifies it with the original chart row by unpack_symbol, including all raw representatives.
2. IU11122SymbolGuard lines 13–90. For subsets of Q, PoolCut is equivalent to SignedCut. The guard uses an internal enumeration of this Q and actual coded relations in obs_some and obs_all. The tests check nonemptiness, properness, strict rounding and downward closure. The ambient space of subsets of Q enforces support. LessQ supplies the definable order on signed codes.
3. IU11122SymbolRowEvents lines 14–59. The raw row graph into the power set of Q has Borel membership tests obtained by pulling back address bits along the total decoder H. Pulling back the signed guard gives the measurable validity event for this row.
4. IU11122SymbolOutput lines 14–76. The definable output relation tests membership of the row in S. It returns the row on success and the supplied default on failure. Every target ray pulls back to the union of a guarded bit test and the failed guard with a fixed test on the default.
5. IU11122ProjectionRoster lines 14–65. The bounded relation over omega and the actual map space uses graph witnesses on every x in S. Internal relate and select give F. The typed readback theorem requires no validity premise beyond H(x) in Y.
6. IU11122SymbolProjections assembles the endpoint and its signed-zero and chart specializations. This proof concerns total Borel symbol maps only. It makes no ground agreement, measure equivalence, outer preservation, forcing or numbered theorem claim.

## Frozen inputs and verification

IU11122SymbolChart and IU11122RealCoordinates have Git blobs 24aef924ee6f71277f331fed14a429352b8e409d and 89770a8ef9ee81c223690cf5baf7801133de7dcc respectively at shalunov/math 700caccd49738ec55ec64a7bc64d3e31519dbad6. The direct import IU11122BinaryRays at 4ee6b05696366ec3958f7391803edf02a6e75ec9 provides dLessQ and lessQ_iff. The previous checkpoint IU11122CoordinateThinning has Git blob be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389 at 1f3b5922a98ff4b552102639df169d521d3bae38. Its original manifest has SHA-256 0c730bf6284204aa24585b00e884cd45ffdddbd6f95bccac98377955c141cb33. The seven thinning modules remain frozen and outside the new import closure.

receipt/inputs.tsv lists all 315 frozen providers with exact paths, pins, source and object identities, direct imports and reachability. receipt/order.txt contains the actual 255 reachable providers followed by six new modules. receipt/new.tsv binds the new source and object bytes. Only the new modules were compiled and independently replayed by name. The stock toolchain is Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Strict trust-zero builds enable kernel checking and fatal warnings and disable both implicit options. All three audit inputs and outputs are bound to the final object. All 37 exports including 26 theorems and the three SymbolValues fields were checked for axioms. Only propext, Classical.choice and Quot.sound occur.

The portable package retains the raw receipt/manifest.tsv, verification scripts, original inputs to the audits and raw receipts. INDEX/members.tsv lists the portable originals. The recorded SHA-256 and Git identities cover intentionally omitted compiled objects, public predecessor bytes and stock inputs.
