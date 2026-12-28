# Cardinal thresholds under determinacy, printed §4.10.1

The reference is shalunov/math, invariants-and-universality/Source/transfinite.tex,
Git blob fc454b516fbc30a9249f198e884834b05e649cd6, label tf:threshold.
All new declarations are in src/IU4101CardinalThresholds.lean.
The previous definitions and lemmas below are in the flat inputs directory.

| Printed lines | Lean proof and scope |
| --- | --- |
| 2128–2133 | IU4101.cardinalThresholds works in any membership structure with internal ZF, omega and AD. It takes a positive ordinal a with an injection into omega. IU4101Chart.setting_exists constructs the original chart at exactly a. Its X, O, J, B, C, E, Q, L, W, T and z are returned together with the fixed diagram and original allocation. This precedes all observers and target choices. IU4102.Native.towerExists also provides a tower for every other ladder. |
| 781, 789–790 | IU4101Interval.lean lines 101–106 use the printed equivalent d_a(j) < b. IU4102.tail is an order isomorphism from d onto the part of a outside j. Threshold requires t ≤ a, d_a(t) < b and b ≤ d_a(j) for every earlier j. thresholdExists proves existence. The argument uses the printed remainder form directly. |
| 2135–2140 | IU4101Chart.both_clauses returns the public IU4101.Both, defined as Tests and Simultaneous. Its first component includes each positive b ≤ a, existence of the least t and the equivalence for every such t and every Z. IU4101.arbitraryMaps expands the graphs and whole fiber. The existential for the copy is an internal injective graph. Z may be empty. |
| 2141–2158 | IU4101Chart.simultaneous_canonization applies simultaneous_pair (IU4101ChartProjection.lean line 62) directly to IU4102Physical.pairRecoding (IU4102BandRecoding.lean line 27). Its source is classRecoding at line 22 on the same Setting and the original s.P.O. The FixedDiagram.pairCriterion implementation in IU4102CodedObservers.lean uses that diagram. IU4101Canon.lean lines 22–33 quantify over every ordinal θ and every list of arbitrary maps on diagram classes. The common graph r is Borel on representatives, preserves and reflects the top relation, and simultaneously realizes the equality kernels at the cuts of one vector. There is no countability bound on θ or regularity condition on the maps. |
| 2159–2170 | The existing IU4101ActualStrictness.lean excludes JumpReduction and AdjacentCode, giving strict_quotient_ladder. IU4101StrictThreshold.lean uses that strictness for the same s and provides strictness_all_heights. These checked results are imported. |
| 2171–2172 | threshold_sufficient uses original_geometry on the chosen tower and IU4101.forcedFiber (IU4101Threshold.lean lines 15–35). canonToCut and cutInTarget yield an injection of Q_j into Z. Monotonicity forces j < t. lowerTail gives an attaining class, and cutInFiber carries Q_b into the actual fiber in the canonical copy. |
| 2172–2177 | threshold_iff uses threshold_necessary from IU4101StrictThreshold.lean. Its avoiding_threshold uses IU4101Fibers.lean lines 132–163 to compose the prefix projection with the supplied injection. Each specified nonempty fiber is a full prefix class. topEmbedding and intervalUpper give the bound separately for this class. The empty fiber is handled directly. A zero remainder invokes positiveAboveZero, with the singleton row from IU4102.tower. No family of representatives is required. |

The all-heights theorem returns Both on its own tower. For each alternate
tower it returns a presentation with prefix geometry and attainment, and Both
using the very same X, O and J. The proof uses the checked native strictness
and recoding constructions. It establishes both printed conclusions under
the stated internal assumptions. It makes no assertion of AD in Lean's
ambient logic and requires no recoding, lift, separation or geometry premise.
