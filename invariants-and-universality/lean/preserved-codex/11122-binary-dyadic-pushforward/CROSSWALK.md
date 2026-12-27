# Binary dyadic pushforward in the same membership model

This checkpoint supplies the binary measure calculation for §11.12.2, geo:l:random, in Geometry-of-Measure-Extensions.tex, manuscript blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. It is a scoped probability result.

## Checked endpoints

**IU11122.binary_dyadic_pushforward** in src/IU11122BinaryPushforward.lean at line 73 takes only V of type IU16410.ZFCModel.{0}. It invokes IU11121.ProductSpace.fair_product V V.one with the internal singleton ordinal. The product index j is V.one times V.omega. Its points x are the actual internal maps from j to V.two. The result keeps the generated event algebra b and probability μ from that product. It constructs the internal dyadic doubling map d, signed-cut carrier S and its generated rational-ray sigma algebra c, binary evaluation graph F from x to S, and probability graph ν on c. The structure BinaryPushforward at line 40 records the conclusions.

**IU11122.binary_on_product** at line 60 works for every given choice of those same singleton fair-product data, dyadic map, exact signed-cut carrier and generated algebra. It constructs F and ν on those carriers. The probability and all membership and graph operations are internal to V. No external interpretation of V.omega is used. There is no countability hypothesis on V.

## Prefixes, branches and mass

* IU11122BinaryRun iterates the pair consisting of level and prefix value, starting at zero. Each step doubles the preceding value and adds the bit read at the ordered pair of the empty set and that level. IU11122BinaryPrefix proves that the value at depth n determines exactly the first n bits and is strictly below Dyadic.width n. These are proofs by the internal induction schema.
* IU11122BitBranches constructs the prefix cylinder on V.one times n. This domain is an internal finite subset of j, and the pattern is a restricted graph of an actual point. The splice operation leaves the prefix intact and fills the tail with a chosen constant. IU11122EveryPrefix proves by internal induction that every integer less than the width occurs. The arithmetic splitting lemma uses the last admissible internal half.
* IU11122BranchMass.branch_weight at line 74 derives the weight from the native axiom of equal cylinder probabilities. The two children have equal mass, form a disjoint partition, and have the parent as their sum. Uniqueness of a half follows from the original sum-grid estimates and reflection for cuts. The weight at depth n is Weight 1 (d.width n) in the native cut language.
* IU11122BranchNull.branch_continuity builds an internal increasing map of complementary prefix cylinders whose union is the complement of the singleton. It proves the exact continuity identity for every positive-rational cut test. The resulting singleton is measurable. Its mass is bounded by the mass of every prefix, which excludes every positive rational by choosing a sufficiently large internal level. branch_null at line 59 includes the original map and continuity evidence. This applies to every path, including both endpoint expansions.

## Signed evaluation and measurability

* IU11122BinaryBands proves the nested cross-multiplied bounds at all internal levels. IU11122BinaryRays uses the actual signed rational pool, order and duplicate-code semantics. A signed test belongs to the limit precisely when it lies strictly below a prefix divided by the level width. IU11122BinaryValue proves the rounded lower-cut conditions, both closed unit bounds, uniqueness, and the internal graph via separation and selection.
* IU11122BinaryBorel.stage_local at line 35 proves that each finite test is controlled by its actual first n coordinates. The union over n is coded inside V via obs_some. binary_meas at line 70 proves measurability into the generated signed-ray algebra. binary_push at line 74 applies the native push_probability theorem to this exact F. PushLaw identifies each ν value with the μ value of any measurable literal preimage.
* IU11122LowerTail and IU11122UpperTail identify equality with a lower or upper dyadic bound precisely by the corresponding zero or one tail. The upper endpoint argument uses growth of the actual width against a product of denominators to handle strict cuts. IU11122DyadicCodes classifies every expansion of a dyadic rational. IU11122BinaryEndpoints.extreme_codes and boundary_codes at lines 44 and 55 give the unique all-zero and all-one paths and exactly the two distinct codes at every interior boundary. The extreme values are the signed zero cut and the principal signed cut at one.

## Actual event laws

Write D for Dyadic.width n, so D starts at one and doubles at each internal successor.

* IU11122DyadicCell.Cell is the signed event (a/D, (a+1)/D]. The lower rational is a member of the cut and the upper rational is excluded. The final cell includes one, and zero is treated separately. cell_delta describes the two literal differences of its preimage and the prefix cylinder.
* IU11122CellMass.dyadic_cell_law at line 85 supplies the target event e, its preimage t, the finite cylinder r, the reference point u, the finite support s and the actual pattern z. BoundaryAdjustment identifies r minus t as the singleton with prefix a and zero tail. For a+1 below D, t minus r is the singleton with prefix a+1 and zero tail. In the top cell t minus r is empty. Both exceptional paths are null. The result gives ν(e) = μ(t) = μ(r) and Weight 1 D (ν(e)).
* IU11122DyadicDistribution and IU11122DyadicCumulative.dyadic_cumulative at line 41 prove the closed lower-ray mass Weight a D for every internal a at most D, including zero and D, again with a literal preimage. The cumulative induction runs in V.
* IU11122DyadicAtoms proves signed singleton measurability and nullity of dyadic fibers. IU11122BinaryPushforward.dyadic_point at line 19 supplies a genuine principal cut z, a realizing point, a measurable singleton in S, a measurable preimage in x and both zero masses for every dyadic endpoint.

The base-four chart supplies prior signed-space tools only. No base-four distribution, external Lebesgue identification, Mathlib-real equivalence, general measure theorem, agreement, thinning, outer-mass preservation, or numbered claim is made here.

## Verification and public providers

The 20 sources follow modules.txt and import the previous public IU11122RealGraphReader graph without changes. The top provider is Git blob 08b24fa521c680898948b82ebfb51f8c4fd3f262 at 700caccd49738ec55ec64a7bc64d3e31519dbad6. The singleton product comes from IU11121GroundMeasure at f2149fde8fb17c52854a8a7169f143dd91a0eb07, Git blob 093d453e10e196bb68c38d02c40f493c2419ec69. The original stock is Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

receipt/inputs.tsv records public commits, paths, Git blobs, sizes, SHA-256 hashes, import edges and object identities for 254 frozen providers, including all 26 predecessors in each of JointReadout and RealGraphReader. The six predecessors outside the reachable closure remain individually marked. receipt/order.txt gives the 268-module project order. receipt/frozen.tsv binds the prior inventories. receipt/new.tsv binds the original sources to the checked objects. receipt/manifest.tsv indexes the checkpoint, excluding itself, development logs and caches.

check.py recorded strict compilation with trust zero, warnings fatal, both implicit options off and kernel checking enabled, followed by separate named leanchecker runs. export.py recorded heads, endpoint selectors and the expanded axiom audit. There are 155 audited declarations including 105 theorems. Their axiom sets lie within propext, Classical.choice and Quot.sound. inventory.py verifies the source and receipt identities and original provider graph. The portable delivery includes unchanged sources and verification evidence. Compiled objects and prior public sources are represented by hashes.
