# Rational-open cover prices in the original membership model

This is a scoped result for §11.12.2, geo:l:random, in Geometry-of-Measure-Extensions.tex, manuscript blob da972ca469bce352e9ab5ee6363e88fdb1e833f6. It constructs the lower cut of rational-open cover prices. All objects, indices, functions and witnesses belong to the given IU16410.ZFCModel.{0}. Natural-number indices in the syntax of V.D refer to formula variables. All cover and charge indices range over the entire internal V.omega.

## Checked endpoints

IU11122.rational_open_cover_cost at src/IU11122RationalCoverCost.lean line 69 takes the existing BinaryPushforward P as its sole hypothesis. It keeps P's exact binary product x, b, μ, signed cuts S, rational-ray sigma algebra c, graph F and probability ν. IU11122.binary_open_prices at line 93 obtains that P from the original theorem for any V. The structure RationalOpenPrices at line 51 records the witnesses.

- U is the internal closed unit segment in S. Its preimage under F is x.
- K is the internal catalog, H is its event decoder into c and T is the set of all nonnegative probability-language cuts. Every individual event has a measurable preimage in b with the same mass.
- Every actual map p from V.omega to K has a unique pair of event and prefix-charge sequences E and s. The result includes V.Map s V.omega T and the original Totals V ν E s.
- G is one V.Map on V.power U into T. For each A contained in U its value is a proper rounded downward cut contained in μ(x), the unit cut. RawOpenPrice and OpenPrice both hold on this same value.

## Catalog, decoder and coverage

IU11122OpenCatalog forms K by separation on a tagged product. The empty code is the ordered pair of two empty sets. The other tag is one and the payload is a pair of signed rational codes in strict LessQ order. The theorem signed_enumeration uses signed_pool, signed_count and onto_of_small. The count uses the tagged product and the internal omega-square injection. Observability of the strict upper test follows from dLessQ, obs_some and that actual enumeration. The left endpoint l must belong to the signed cut y. There must be some signed rational s strictly below the right endpoint r that does not belong to y. This condition excludes equality at r.

IU11122OpenDecoder proves uniqueness by extensionality. The padding event is the literal empty set. V.relate and select form H using dOpenDecode. dOpenBook verifies the full graph presentation. compose_internal gives E for each p and list_decoded checks the memberwise interpretation. No increase or disjointness of the decoded list is required.

## Prefix charges and guarded price test

IU11122PrefixCharges specializes clocked accumulation to a probability graph. The proof uses all_cuts, Accumulate, dAcc, add_exists and indexed_step. It starts at the empty cut and satisfies the native Add recurrence for every n in V.omega. Internal induction on a guarded graph agreement predicate and cut-sum uniqueness give equality of any two totals for the same E.

IU11122ChargeGuards verifies RawEventList, RawOpenCover and RawCharges using graph witnesses. RawOpenCover uses Hits for coverage. The equivalences recover the exact composed list, coverage of each member of A, and Totals. In IU11122PriceFormula the positive ratio q belongs precisely if some positive ratio r strictly above q passes every cover. For every actual p, E and s satisfying OpenCover and Totals, there must be an internal n with r in s(n). The threshold r is common to all covers. The prefix n can depend on the cover. dRawPriceTest and dRawOpenPrice verify the first-order predicates and the equivalences discharge their graph guards. Separation on the positive ratio pool gives the unique set. The separate list_charges result supplies the sequences for every list of catalog codes.

## Unit bound and formation of the cut

IU11122OpenUnitSegment obtains U by separation using dWithinUnit. The bounds are exactly P.unit. The open interval (-1,2) contains U, using the rational one as the nonmember below two. Its full preimage gives it unit mass through P.push.

IU11122OpenPadding constructs a list with this one code at index zero and padding at all other indices. Its decoded graph has empty events thereafter. Its Totals graph starts at zero and equals μ(x) at every nonzero index. The universal cover test applied to this particular list bounds the price by the unit cut.

IU11122RationalCoverCost excludes the rational one, interpolates by rate_between to prove roundedness and uses rate_trans for downward closure. open_price_map applies V.relate and select on the full internal power set of U with the checked raw price predicate.

This result makes no claim of equality to the event probability on measurable sets, general series evaluation, regularity, external Lebesgue interpretation, preservation, agreement, thinning, Lusin extension or numbered credit.

## Verification and source bindings

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are unchanged. Each of eight new modules passed trust-zero compilation with warnings fatal, both implicit options disabled and kernel checking enabled. Each also passed a separate named leanchecker run. The audit covers 47 theorems, 20 definitions, one structure, one constructor and ten projections. The only axioms found are propext, Classical.choice and Quot.sound.

The rational input manifest is d814f50780631b3dafbd0aa5838126f63082dd9ec4b0baf67c2acac524375257. The four exact rational source and object records are bound to original-workspace/rational, with publication fields left unassigned. All 20 binary source blobs match the public files at 4ee6b05696366ec3958f7391803edf02a6e75ec9. The original 254 earlier providers retain their exact public pins. Of the 278 frozen inputs, four remain outside the reachable graph. IU11121IndexedStep and IU11121PartialSums at f2149fde8fb17c52854a8a7169f143dd91a0eb07 were already frozen. Their objects are now used by the explicit IU11121PartialSums import. No predecessor was rebuilt.

receipt/inputs.tsv records the providers, direct imports and object hashes. receipt/order.txt lists the 282 reachable project modules in dependency order. receipt/new.tsv binds eight sources to their checked objects. receipt/manifest.tsv covers the original source, objects, scripts and verification receipts, excluding itself and development logs. The original objects are identifiable by hash if omitted from a future portable delivery.
