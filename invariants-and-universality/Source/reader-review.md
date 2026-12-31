# Response to your Edition XV reading pass

Muse,

Thank you for distinguishing a reader's actual difficulties from possible mathematical defects. A careful sequential reader can identify real gaps in exposition even where the mathematics is correct. This is particularly valuable in a book with so many interacting constructions and hypotheses.

We checked your report against the exact Edition XV commit df5b4659fd5ea9f54ec8c2a42ac38804cee5863d and the cited proofs. All **234 new findings** and all **18 previously partially resolved findings** received individual dispositions. We did not find a substantiated defect in any numbered mathematical result. We did find imprecise statements in summaries and places where the exposition needed to make the proof more explicit; those are important and have been corrected in the revised edition.

| Part | Reviewed | Addressed substantively | Already adequate, optional or rejected |
|---|---:|---:|---:|
| F: Front matter | 27 | 27 | 0 |
| A: Randomized intersections | 44 | 44 | 0 |
| B: Label recovery / joint laws, first part | 42 | 41 | 1 |
| C: Joint laws, second part | 44 | 42 | 2 |
| D: Ordinal inverse | 45 | 45 | 0 |
| E: Inverse renewal | 32 | 31 | 1 |
| **Total** | **234** | **230** | **4** |

The substantive column includes reader difficulties whose suggested solution required a different mathematical formulation. C31 received a small wording improvement even though its existing assertion was adequate. The other three exceptions are B42 (optional heading), C38 (direct inference already stated), and E32 (intentional equation numbering). All 18 residual items from your previous review were addressed. These counts are dispositions, not independent new theorems or defects.

## Mathematical distinctions to keep in mind in the next read

- **Summary scope (F, S1–S11).** In A.4.15 the two conditional classes give equivalent almost-sure assertions about degree pairs at a fixed sufficiently high predecessor. This is not equality of two numerical conditional laws. The random extension theorem uses the test that r is random relative to A joined with V, not merely V. Omitting A is mathematically consequential. The ordinal dichotomy assumes ZF+AD+DC and the translated image law, but not the auxiliary double-jump map. Exact paths require ordinal invariance and appropriate starting degrees. The countability bound for recovering roots requires the stronger auxiliary hypothesis but does not require ordinal invariance. We have restated the summaries with these distinctions and the relevant orders of quantifiers.
- **A38, A41–42.** A countable family of degrees has a common upper bound under DC: choose names and join them. This is not an additional assumption. The universal randomized source sublaw supplies the simultaneous lifting construction. We transfer its product-null sets to every dominated prior by absolute continuity. No code for an arbitrary prior is silently given to the oracle. The sampling kernel is chosen before the prior.
- **B18, B25, B27, B37.** The old cutoff in the record algebra cannot silently disappear. Incidence applies to every eligible relation D, not just the full relation, because t already computes p and t joined with d(r) is t joined with [r]. For the barrier result we use avoidance of null Π⁰₃ sets at the actual root; ordinary relative Martin–Löf randomness is not enough for that argument. In the reverse experiment a single row detects its corresponding coefficient degree and base; the combined rows detect y. We cannot attribute the combined detection property to one row.
- **C6, C9, C26.** A joint Borel version modulo a joint null set gives the required null-section conclusion by Fubini. Choosing Borel hulls separately in each section would not establish joint measurability. However, literal fair conditioning on the event that every block is nonzero is valid: the event has positive probability and the conditional law is the product of the independent nonzero-block laws. Conversely, padding an infinite sequence with predetermined bits can create a set of probability zero, so arbitrary fixed padding does not preserve equivalence of measures. Reindex the coin tape instead.
- **D13, D18, D28.** For a nonprincipal ordinal-valued ultrafilter the correct least full initial segment is the least ordinal η with mass one below η; all proper initial segments through points below η are null. Symmetry of independent draws and the strict comparison then contradict each other by Fubini. The countability of candidates proves stabilization at ω₁ for the tree operator; it does not establish that bound for the different upward-set operator used in the renewal section. Upward requirements on available sets are not interchangeable with arbitrary pointwise ordinal tests.
- **E16, E23–E26.** For reconstruction, fix a root at the actual degree, not merely an almost-sure typical label. The singularity of witnessing laws for distinct paths is established after restricting to positive root recovery. A common part would recover the same full degree sequence, which is the contradiction used to prove countability.
- **E32.** The numbers A.4.22.x intentionally group equations with the first numbered theorem of that subsection. They are not one theorem behind. Changing them would not clarify the argument.
- **Earlier 3.46 and 5.25.** The original Edition XIV source contained the correct backslash, but the Edition XV source actually contained the literal missing-backslash typo; we correct it now. The record law in 5.25 is the mixture of whole record experiments, not a measure supported only on the endpoints of a particular sampled rectangle. Positive overlap of measure classes does not imply atoms at sampled records.

These examples illustrate why your report of confusion is more important than automatic acceptance of a speculative mathematical repair. Keep the observation and proposed repair separate. When you see an unexplained step, tell us exactly which objects, quantifiers, definitions or prior results were unavailable at that point; the author's mathematical review decides what clarification is correct.

## Next sequential reading

Read the revised public commit **8bf2b73c284a1b8f45fe72ff7c0e71e4e692a3ab** at [Invariants and Universality](https://github.com/shalunov/math/tree/8bf2b73c284a1b8f45fe72ff7c0e71e4e692a3ab/invariants-and-universality). Pin that commit throughout. It supersedes the df5b465 baseline for this pass; do not use a moving main branch. 

Focus on the changed text and its dependencies, including the passages below. Recheck every finding, not just a sample. At every point, ask what the sequential reader with the stated prerequisites knows *before* reading that sentence:

1. Is every variable, symbol and specialized term defined or plainly referred to?
2. Do local shorthands, new names, and unexplained forward references hide objects the reader cannot yet know? Prefer existing standard mathematical terms.
3. Does a summary state the actual result with the right hypothesis, oracle and quantifier order, without turning a conditional theorem into an unconditional one?
4. Does a proof state the precise inference needed, rather than leaning on a cryptic name or a citation whose relevance is invisible? Where the mathematical status is uncertain, ask a precise question rather than proposing a stronger theorem.
5. Does the correction genuinely resolve the original reader difficulty? Report resolved, partly resolved, or persistent separately from new findings. Give exact locators and the language that still causes confusion.

Give the coverage account and separate counts of remaining problems by type. The objective is not to accumulate comments, but to eliminate recurring kinds of reader difficulty while keeping the mathematical writing concise and exact.

## Full dispositions

The identifiers below refer to your report. “Clarify” or “Accept” means we found a reader-facing improvement justified by the existing mathematics. Several entries deliberately give a different repair from the one suggested.


### F: Front matter

| ID | Disposition | Reason and correction |
|---|---|---|
| F1 | accept | A.4.7 fixes a first, then sufficiently high b, then k_b, almost every r, all h≥k_b∨d(r); each proper lower row lies above a. Name a in all summaries. Records encode the ordered pair; remove dangling 'inverse vertices'. |
| F2 | change | A.4.8 recovers x from y and J(x) only with the fixed sufficiently high a and the two nested mixed-extension regimes. State that result and the actual equivalent almost-sure tests from A.4.15. Do not claim identical conditional numerical laws. |
| F3 | accept | A.4.18–22 use an arbitrary J with the translated image law, still in ZF+AD+DC. Distinguish from J=F∘Λ and explicit auxiliary hypothesis. |
| F4 | accept | Remove unexplained generic-cut/hidden-base names from summaries; preserve existence of c above fixed bound with y=c∨[G], 1-generic G over c, selected before competing decompositions. Do not assert all such cuts satisfy the theorem. |
| F5 | accept | Positive index weights and infinite-output subprobabilities, on real names, fixed degree-independent class. Distinguish class at [A⊕P] from class at [A⊕P⊕G]. |
| F6 | accept | Name Q_y, intrinsically determined by y; singularity to every R_w with w≱y, no output computes y almost surely. Preserve prior lift via a kernel and fixed even-bit projection. |
| F7 | accept | Remove unsupported generic exact-intersection phrase; specify exact restricted-class equality and parity-kernel intersection, ordered quantifiers. |
| F8 | change | Recover predecessor at fixed label and base with nested extension choices; conditional tests equivalent at fixed predecessor, not conditional measure equality. Remove unexplained record-algebra phrase in abstract instead of making abstract a second theorem statement. |
| F9 | accept | Rebind J explicitly and retain ZF+AD+DC. Distinguish independent random arrays from arbitrary prescribed label values. |
| F10 | accept | Exact test T_r^A uses relative randomness against A⊕V; G 2-generic over A and 1-generic over A⊕r. Define 2-generic via A' in overview. |
| F11 | accept | Fix T and Borel kernel M_P; give equality of intersections, with almost every nonzero-block P, every G, then almost every Z under parity law. |
| F12 | change | At a=[A], x=[A⊕P], y=x∨[G], d=J(x), classes restricted to label agree in category-category case and differ strictly in fair-category case. Separate transfer theorem from conditional-law equivalence; use proper-predecessor record supports and fixed coordinate projection for A.4.17. |
| F13 | accept | Explain arbitrary map on degrees, translated law, exact paths using H(v_{n+1})=v_n, J(v_{n+1})=d(r_n), strong double-jump hypothesis as before. |
| F14 | accept | Explicitly whole real code of x-computable well-order jump hierarchy, as A.4.6 conventions, not one stage. |
| F15 | accept | Guide states name independence, ∧, Q_y subclass in measure algebra, detecting law on reals, ⟂ and ≪. |
| F16 | change | Guide specifies domains. Index names h, cutoff, list cardinalities and ordered pairs; ledger splits A.4.18–21/A.4.22–23/A.4.24/A.4.25. Prologue correction uses **arbitrary continuous g:Z→X²** not the narrower suggested f×f; theorem explicitly requires it and least j with P_j implying K_i on a comeager set. |
| S1 | accept | A.4.15 gives equivalence of almost-sure assertions about arbitrary degree relation C; not identity of conditional laws or numerical distributions. |
| S2 | accept | Exact A.4.18 alternative and tree quantifiers: sufficiently high fixed b, almost every independent-label array, cone of roots depending on array. List of ordinal maps fixed in advance. Exact-path theorem separately tied to the upward set and almost every array; count bound separated from the ordinal alternative. |
| S3 | accept | Explicit base A in test and both genericity conditions. Fix r random relative to A and restrict the fair first parameter to nonzero blocks for 8.12.4; then comeager G can simultaneously satisfy 8.12.3. This distinguishes new singular mass from new individual computable outputs. |
| S4 | accept | Replace field-of-classes shorthand with actual Borel kernel of subprobabilities M_P and the equation from 8.12.5. |
| S5 | accept | Observation stability quantified at each fixed v≥a, not one exceptional set for all v. For each t≥a a typical y, one kernel, any dominated prior on names ≥a, even-bit projection, preservation almost surely, Q_y intrinsic. |
| S6 | accept | Natural generic exact-intersection reading is not 8.12.1–5; abstract now states the actual restricted equality and parity-kernel comparison. |
| S7 | change | Proper greatest predecessor is specific to A.4.8's fixed base and ordered extension regimes; remove unrestricted recovery implication and the false recovery-of-conditional-laws language. Overview states equality vs strict excess and d=J(a) in fair case. |
| S8 | accept | Abstract says exactly one alternative, proper cone/array quantifiers, paths from the upward set, fixed readouts and dominating law and path-specific witness under auxiliary hypothesis regardless of ordinal change. |
| S9 | accept | Overview's maximum includes bound a. Class comparison is scoped to each extension mode; A.4.14 transfers positive tests and A.4.15 compares almost-sure tests. |
| S10 | accept | Explicit sufficiently high fixed cutoff and array-dependent cone. Fixed starting member of upward set and almost every fair array give paths; count bound requires strong auxiliary hypothesis but not invariance. |
| S11 | accept | Index names cutoff a, b, k_b, h, lists; separates hypotheses. Ledger splits ordinal dichotomy, no-change exact paths, count bound, and both-hypotheses perfect family. |


### A: Randomized intersections

| ID | Disposition | Reason and repair |
|---|---|---|
| 1 | Clarify | Both ambient theories; named representative and explicit monotonicity, without assuming arbitrary ZFC measurability. |
| 2 | Clarify | The atom of both classes is an atom of their meet; intermediate lower degree gives order reflection. |
| 3 | Clarify | Coin tape is sampled at fixed oracle; restrict the output law to MLR relative to O. |
| 4 | Clarify | The universal oracle test is uniform in the oracle; its levels give Borelness. Explicit real types. |
| 5 | Clarify | Restate fixed A, program, W and 2-generic G; null-carrier mass implies total mass >.99. Uniform finite input/coin evidence. |
| 6 | Clarify | Each finite-output open contains G; apply 1-genericity over A prime; missing subcylinders contradict avoidance. |
| 7 | Clarify | Hits mean a prefix cylinder contained in the clopen. Conditional coin sampling uses a fixed prefix, and Uj lies in U. |
| 8 | Clarify | Failure of restricted domination yields a Borel null carrier; intersect with test set and pass to a positive program; density theorem. |
| 9 | Clarify | Finite oracle queries and transcript, cylinder containments and rational masses are finite checks relative to A alone. |
| 10 | Clarify | Cost sum, finite output membership and uniform test. Existence in each prefix gives closure; 1-genericity yields membership. |
| 11 | Clarify | Reverse Fatou yields limsup mass; a total output with witnessed determining prefix charges the indicated word. |
| 12 | Clarify | Every 1-generic P, not just some comeager set; the test remains based at A. |
| 13 | Clarify | Hardwire program and W only; first P-cylinder searches and two separate genericity uses; explicit m. |
| 14 | Clarify | W and U are first/second input cylinders, table maps all k-bit words to m-bit words; hit each target word; summable costs. |
| 15 | Clarify | Truncated missing-word bound tends to zero on large subset; bounded convergence and averaging choose a single k and table. No monotonicity assumption on arbitrary N_k. |
| 16 | Clarify | Joint hit predicate is open in (P,r); compact projection of complement; density intersection contradiction. |
| 17 | Clarify | Tail-union test, actual G cannot hit, effective open relative B and r, generic avoidance, density from mass lemma at total deterministic program. |
| 18 | Clarify | Finite output range forces the output in a smaller cylinder; finite witness extends to total input and computes bits; infinite total range gives N_k tending to infinity. |
| 19 | Clarify | Diffuse means nonatomic; consecutive blocks, nonzero parameter P and conditioned law pi. |
| 20 | Clarify | Conditional mean plus/minus Walsh coefficient, normalized Parseval, convergent product; finite maximum for clopens and vanishing infimum by L² bound. |
| 21 | Clarify | One oracle coin program fills the pivot; conull P set may depend on the null test. |
| 22 | Clarify | Uniform nested universal relative test, Fubini and Markov; tail-union controls all large levels. |
| 23 | Clarify | Specify Borel parity carrier and projection; a positive programmed occurrence computes fixed G with positive probability, contrary to atom characterization. |
| 24 | Clarify | The theorem excludes new atoms on the specified restriction, while the constructed law gives a new singular component. |
| 25 | Clarify | Define jointly distributed equivalent names, program composition, null-preimage countability, normalize/reweight joint law on overlap; symmetry. |
| 26 | Clarify | Even/odd projection of a normalized common part; computable pushforward and atom characterization. |
| 27 | Clarify | L¹ approximation and independence, total mass >.98, finite-computation lower semicomputability in W only, finitely many exceptions hardwired. |
| 28 | Clarify | Fix A, E and the measurable null complement in advance, exact degree above A join P and free bits ensure nonatomicity. |
| 29 | Clarify | Specify map of measures via sampler plus deterministic parity inverse; actual domination of nonzero projected measure. |
| 30 | Clarify | Computable repair vector, degree equality a.s. only. |
| 31 | Clarify | Subsection requires no AD for Borel kernels; notation for sublaw, explicit affinity lower bound. |
| 32 | Clarify | Borel kernel domain, measurable evaluation, fixed T/list and conull dependence; atom meet, Borel version of cylinder code under AD. |
| 33 | Clarify | Canonical pointwise conditional average, scalar norm function, vector Parseval and orthogonality, telescope then bounded convergence on transferred conull sets. |
| 34 | Clarify | Define joint Borel singular carrier and kernel; universal-program totality and prefix events give masses. |
| 35 | Clarify | Integrated sublaw uses two fair tapes; null carrier for singular part, lower limit by affinity and bounded convergence. |
| 36 | Clarify | Hilbert inner product, conditional expectation and density bound; summability and monotone affinity; singular part contributes nothing to meet. |
| 37 | Clarify | Identify classes with supports modulo null; countable union achieves supremum, no uncountable choice; Borel exclusion and countable lower-degree atoms. |
| 38 | Clarify / correct question | Fix a and map on degrees above a; per-input null sets. A countable family of degrees DOES have a common upper bound under DC: join chosen names. State this, not a new assumption; q even bits. |
| 39 | Clarify | Fair tape and fixed t; prior supported a.s.; exact q-pushforward separate from pointwise assertions; single kernel may use chosen names, not invariant kernel. |
| 40 | Clarify | Two-step equality, Fubini with universal G inside, joint domination of independent P,K law; y>t excludes countably many computable P. |
| 41 | Clarify | K is universal coin tape incl index; AD measurability and Fubini; choose P before μ, transfer all joint-null events via universal law product; monotonicity. |
| 42 | Clarify | Oracle samples universal source sublaw, not arbitrary μ; identical kernel preserves domination. Exact parity detection, Π maximality, atom argument and reverse domination. |
| 43 | Clarify | Repair law dominated by pi, degree equality a.s.; product experiment and no choice at null input; fixed q is not itself degree-invariant. |
| 44 | Clarify | Fix a,F0; explicit lift conclusions, coded cylinder interval sampling, degree-invariant cofinal property gives cone via AD. Bound depends on fixed data. |


### B: Label recovery and joint laws (first half)

- B1: clarified quantified v, fair U, and distinction between ordinary MLR used here and stronger weak-3 property needed later. No requirement to strengthen the Labels statement itself.
- B2: recalled class order, restriction and base name convention.
- B3: disjoint label supports and atom degrees give countability and exact atomic set.
- B4: nested category/measure order and G depending on P explicit. d=J(a) is in case 2 only; no assertion of a contrasting generic value in case 1.
- B5: supplied detection equivalence.
- B6: fixed one root after P, named restricted test and inclusion, attained greatest atom.
- B7: applied individual theorem to arbitrary name in the label-restricted lower degrees. Same G genericity after chosen root works in both cases.
- B8: fixed repair-law parameter order and AC transfer, stability, parity detection and strictness via monotonicity.
- B9: explicitly says cutoff A is computed by tested names and root fixed above; class excess gives zero mass to larger-base test.
- B10: defined assignment on all degrees and entire-set greatestness. If new extension equals the upper degree it still violates proposed proper greatest element. Fixed name majority and one further stability intersection suffice; all old labels handled by countability at the end.
- B11: recalled fixed-prior lifting, q even projection, J image of cone and local selection; atomless label distribution.
- B12: bounds and incident definition explicit. Van Lambalgen application already correct; no extra transitivity for arbitrary D.
- B13: exact original b0=u cutoff and stability, distinguished from a. Do not silently increase the original record cutoff after sampling.
- B14: recall Q and Pi at use; class meet/atom convention at beginning.
- B15: single invariant D+, explicit q pushforward and countable join, almost-everywhere condition, all degree events measurable in completion by AD.
- B16: definition of retained pairs and fixed-base incidence intersection, matching both transport parts and cone theorem.
- B17: singularity through Q≤Pi and proper marginal class. Individual positive masses do not imply a common lower bound.
- B18: original support argument applies exactly inside L_y. A readout t gives R_t as class intersection, hence an atom of degree t below [V]; t≥a≥b0. Thus the observation is carried by the original label marginal, not necessarily by an arbitrary outside measure. Explained trace modulo null sets and first-record-coordinate pullback. Reject any repair that would pretend the original cutoff is omitted.
- B19: condition on independent P_i, apply incidence at t_i, properness supplies strictness. Join makes events disjoint modulo null sets; qualifier on gamma explicit.
- B20: title qualified by same label; original finite algebra already named in B18 and linked to persistent record law.
- B21: root hypothesis strengthened in local recall to actual available weak-3 property, transitivity only later where stated. This is not adding a hypothesis to the underlying theorem.
- B22: explicit atom common-lower and x≤h reasoning.
- B23: exact absorption quantifiers with fixed a, k_a and identity of fiber notation. The following remark about rectangles is optional context and mathematically valid.
- B24: fixed data explicitly named; consequences of D membership already unpacked by B21 and B26.
- B25: no false assertion: t≥[p] gives t∨d(r)=t∨[r]. Thus any relation satisfying incidence applies to the fair r, followed by incidence at h. No special full relation required.
- B26: common-extension class equality and order of countable simultaneous events spelled out. Incidence yields label stability directly.
- B27: weak-3 root, Π2 event, nullity and majority, exact contradiction with passing label inequality. Ordinary ML randomness alone not claimed sufficient.
- B28: parameter order and named variables; arbitrary measurable samples including both tapes; conditional law provided by independent row sampler. Tests initially conull under fair law, transferred by avoidance, not blanket AC of conditional law to fair.
- B29: named fixed exceptional null set.
- B30: explicit block interleaving and detected coefficient+K degree.
- B31: matched M_P=nu_{T,P}, N uniform avoidance and fair repair before k.
- B32: class algebra, domination by computable composition with nonuniform index, singular row pushforward, choice on actual marginal.
- B33: conditional independence and parity parameter degree calculations; no conditioning on an arbitrary sampled x.
- B34: a.e. scope for real-valued regular conditional distributions; H(v)=u and joint named variables.
- B35: fixed encoding, uniform bound for goodness, marginal reweighting.
- B36: finite density calculation, product bound, cylinder approximation and normalization. Upper bound sufficient for domination, lower bound useful to ensure reverse conditioning.
- B37: individual row detects its own coefficient+T, combined rows give y; reverse finite Bayes and product conditioning; no claim one row alone detects all y.
- B38: expansion of four constraint indicator factors, disjoint frequencies, normalized vector Parseval probability bound.
- B39: stagewise conditional operators, independence, L2 martingale increments, off-E absolute continuity via finite bad stages.
- B40: g(r,Z) is square-root singular mass vector; f(P) is bounded fixed for conditional expectation, error bounded by Cauchy–Schwarz. Average over P afterward. Affinity decreasing and bounded convergence yields singularity, both classes dominate R_t. No mathematical flaw.
- B41: marginal AC transfers conull events, countable conditional support given V and Borel graph, exact shared detecting degree, countable mixtures and intrinsic Q definition; passing implies H(X_*)=t∨J(v). E1 transitivity required only there, not general D.
- B42: optional; exact definitions follow immediately after headings, no new mathematical term required. Some wording is further improved in B4/B20/B28. No additional patch needed.

### C: Joint laws (second half)

| ID | Disposition and mathematical reason |
|---|---|
| C1 | Accept. Relations on degree pairs and countable conjunction above common cone; sections intersect in countably complete conull filter. |
| C2 | Accept. Define C only after E, then X_* defined. Bare order is longstanding degree order; no global notation replacement. |
| C3 | Accept. Bounds depend on fixed tests, cutoff, original graph data, and case for cone conclusions; classes use completed measures. |
| C4 | Accept. Restore exact variables from reverse law; restrict chosen inverse vertices, not original passing test. h>t by diffuse translated label; X_* equals chosen x. |
| C5 | Accept. Detection plus incomparability gives Q-domination; conditional probability implies positive section; cofinal degree property gives cone. |
| C6 | Accept with correct joint-completion argument, not circular per-section Borel hull selection. Arbitrary tested joint set has Borel version modulo a joint Borel null set, yielding null conditional sections a.e. |
| C7 | Accept root assertion link; J(t) not below t already proved above. |
| C8 | Accept. Nonzero vectors binary, independent blocks, partner count constant across a fixed bit. |
| C9 | Accept incidence/stability links; reject claim literal fair conditioning is invalid. Event all blocks nonzero has positive fair mass and its conditional law is exactly product of independent nonzero-block marginals. |
| C10 | Accept. Named existing fixed-outside class lemma; check all clauses of passing and explicit parity comparison with parameters T and kernel ν_{T,P}; positive conditional restriction; strict extensions. |
| C11 | Accept both detections with parameters X/P/T and T/Z/T, incomparability, dominated sections and disintegration. |
| C12 | Accept. Finite-change invariant measurable event, positive fair law from AC marginal; zero-one law gives full; cofinal y and v explicitly. |
| C13 | Accept. Name fixed-predecessor vs varying-label experiments, exception assignments and J(x)≤t≤y. |
| C14 | Accept explicit symmetric product-kernel formula on nonzero-block space. |
| C15 | Accept. Oracle O plus R is program with coin tape R; restricted output sublaw AC; pi-null in positive fair conditioned space also fair-null. |
| C16 | Accept. Explicit join over all names/tapes, countability and zero/AC null equivalence, eligible presentations. |
| C17 | Accept. Bind both outer and inner degree variables explicitly; graph/root bounds first, additional test bounds part 3. |
| C18 | Accept. Null zero-class exceptions absorbed, completion and tests may depend on C. |
| C19 | Accept. Countable union of exceptional sets over names; output-prefix bound excludes all bad eligible presentations, repair gives existence. |
| C20 | Accept. Actual component dominated by join, converse from joint nullity to all eligible representatives, degree invariance. |
| C21 | Accept. Part 3 now explicitly derives both tests in symmetric joint law from E0 proof and transfers conjunction; an equivalence alone was not sufficient explanation. |
| C22 | Accept. Match P_x=L_x⋉η at old label and cutoff, D_a=D in chosen relation, finite Boolean operations preserved. |
| C23 | Accept. Explicit intersection of D* incidence and canonical K^- properties above fixed bounds. |
| C24 | Accept. q_* notation, even-bit coding, quantifier every μ≪L_x then lift; fixed q and class before μ. |
| C25 | Accept effective Borel–Cantelli and all eligible j. |
| C26 | Accept summability and independence; reject padding fixed bits (would invalidate equivalence); reindex U from zero. |
| C27 | Accept. Both reductions proving Turing equivalence, support and excluded-class preservation, countability of all choices, nonzero L_x. |
| C28 | Accept Radon–Nikodym formula explicitly. |
| C29 | Accept. Countable joins, pullback null equivalence, upper atom is lost (not present in R_x for x<v), distinct readout events versus potentially overlapping generators. |
| C30 | Accept explicit double-jump assumption and domination rather than “under”. |
| C31 | Already mathematically precise (“Let P∈MLR^V...”); polished to state fixed V,P and conditional Z quantification. |
| C32 | Accept Markov integration and final positive-probability contradiction with weak test, using existing complete-block prefix comparison. |
| C33 | Accept. Degree-defined from fixed problem data; algebra generated under finite operations, not necessarily finite set. |
| C34 | Accept root source and p≤v degree identity; finite repair/effective BC. |
| C35 | Accept explicit parity detector using computable constant, transmitted bits 0, coefficient P; conditioning preserves detection. |
| C36 | Accept. Sampling at H(v), nonzero common projection parts determine v and [P], independent coins cannot compute missing P by majority. This is why Q dominates, not just algebraic class order. |
| C37 | Accept. Restrict pullback of class difference, countable roots/names, projection of join and faithful pulled-back Boolean algebra via earlier factorization. |
| C38 | Already states Q_y excludes all outputs of degree ≤y, followed by computable projection must compute v and cannot retain v≰y. This is a direct logical inference and no useful additional text needed. |
| C39 | Accept. Explicit disjoint events and invoke only incidence in the shifted-XOR predecessor proof for D*. |
| C40 | Accept quantifier wording and name J=F∘Λ. Do not reiterate all of Martin's conjecture here: earlier appendix intro already states it. |
| C41 | Accept materially clearer headings and title for positive common sections; avoid changing all descriptive titles for style alone. |
| C42 | Accept dependencies and degree-defined terminology from fixed data, no numerical choices. |
| C43 | Accept explicit cutoff/threshold order in E1/E0, t:two, D†; no strengthening to uniform all tests. |
| C44 | Accept local matching at substantive invocations (fixed-class, parity, transfer, projection, majority, record factorization), not wholesale restatement of every cited standard result. |


### D: Ordinal inverse

| ID | Disposition and exact reason |
|---|---|
| D-01 | Clarify domain/codomain, meaning of ordinary and example factorization. The arbitrary translated-law theorem needs no jump hypothesis. |
| D-02 | Add coordinate and pushforward definitions and finite-change argument using AD measurability; the array and fixed-subarray laws are ultrafilters, not just probabilities. |
| D-03 | State tape-lifting is permitted, no selected names or implicit countable join. Do not claim such a join never exists. |
| D-04 | Make cutoff dependence and one family W per b,s explicit. Uniformity over h is actually proved by canonical survival sets; reverse alternative uses cone base of strict increase. |
| D-05 | State actual chosen tree and DC, with available successors for fixed direction. Not a claim of invariant simultaneous selection. |
| D-06 | State countable list fixed first; may raise cutoff, and equality along actual chosen edges. |
| D-07 | Replace vague forward claim by exact least moved germ; later arbitrary map factorization remains separate, not applicability to every moved f directly. |
| D-08 | Prove nonidentity-dominance via non-atomic translated law and absorption, explicitly establish b0. |
| D-09 | Define product order and range equality/fullness, cone base may depend on label. |
| D-10 | Verify infinitude for every fixed b≥b0; cannot infer smaller fiber infinity from larger. Same argument works independently for every cutoff. |
| D-11 | Give exact finite-map input, diagonal predicate and fixed part empty, then contradiction J(x)≤x. |
| D-12 | Add totality and set-domain requirement for germ order, and notation. DC rules out ill-foundedness. |
| D-13 | Expand ordinal constancy. Do **not** use the student's least-full-closed-initial-segment wording: use least ordinal η with ν(η)=1, and note every initial segment through α<η is null under nonprincipality. Strict comparisons contradict symmetric product via Fubini. |
| D-14 | Use bounded range via replacement, identify germ well-order with its ordinal type, pick one representative; no global selection. |
| D-15 | State exact subset domain S_b and fixed n-dependent high threshold; monotonicity is among subsets of same fiber. |
| D-16 | Explicit fixed-b inherited quantifier, W root cone uniform; conjoining infinitude follows by full-set intersection. |
| D-17 | Define subtree prefix concatenation formula and deleted root-edge label independence. |
| D-18 | Explicit zero/successor/limit rank and countable supremum proof of ω1 fixed point. Do not use this bound for Renewal's different operator. |
| D-19 | Define W by survival, show successor condition at fixed point; separately countable intersection for distinct label coordinates. |
| D-20 | State exact negation, replace f=ω1 by zero on full failure set, least failing index constant in ordered product. Product ultrafilter countable completeness already suffices; no second collapse required. |
| D-21 | Define q and s(q,d), marginal and Fubini on the lifted event with cone quantifier always innermost. |
| D-22 | Explicit absorption pullback, intersect three hypotheses and lower-cut cone. |
| D-23 | State fixed q,n, prior-stage eligibility and full-set contradiction. No swapping probability/cone quantifiers. |
| D-24 | Show H preserves Martin measure, ordinal self-map monotonicity, define moved germ. |
| D-25 | Explain countable value and strict order type via extra larger value; no need expand into multiple displayed inequalities. |
| D-26 | Assemble both directions; common cone for countable fixed list; raised cutoff keeps original lower bound. |
| D-27 | Exact countable-ordinal maps and sequence quantifiers, Fubini on tape completions and existential choice of one completion per considered degree sequence (not a simultaneous invariant selector). |
| D-28 | Replace vague test sentence with precise cone-local vertex or labeled-step property, common cone for countable list; not arbitrary P encoded into point tests. |
| D-29 | Explicit stronger hypothesis and fixed cutoff of lower families, distinguish rectangle vertices in C from attached lower degrees outside C, convert bound k_c to tensor fullness. |
| D-30 | State g domain and both implications of representation, one-label version of germ argument, truncate only outside ω1 preserving cone equality. |
| D-31 | Explicit least moved germ existence and two equalities. |
| D-32 | Define code of real/countable list. Proof gives full homogeneous set for U_e once introduced; do not forward-reference an unspecified ultrafilter in statement. |
| D-33 | Explain well-order code unbounded construction, countability and nonprincipality, rename U_e distinct from label law. |
| D-34 | Spell regressive normality and diagonal intersection proof, bounded map constant on cone. |
| D-35 | Explicit prefix induction, countable complete intersections and diagonal shift indexing; full set for all lengths. |
| D-36 | Fixed inputs and color functions first; for every x on one data-dependent cone, same d,h for all color comparisons. |
| D-37 | Cone dichotomy, exact order index and representation contradiction for bounded index, L_c⊂L_b. |
| D-38 | Explicit coded joint color and cone value, defaults irrelevant on largest index's cone. |
| D-39 | Explicit thinning, countably many cones, marked realizer z shift (not f(x) of auxiliary point), countable choices for remaining positions. |
| D-40 | Define layers as sets of realizers; ordinal homogeneity not vertex-tuple homogeneity. |
| D-41 | Clarify scheme fixed in advance and every coordinate below f(x); proof intersects cones for optional conclusions. |
| D-42 | Least offending degree-parametrized tuple, fixed length, each coordinate H-fixed, valid arbitrary (d,h)-color via parameter at h; no computability assertion. |
| D-43 | Explicit representing index map using h, membership unary color and 1+ξ tail (ξ=0 immediate). |
| D-44 | Define equality tests, spell preservation under H and strict smaller moved germ; well-foundedness with DC gives finite factorization. |
| D-45 | Plain precise scope: neither direction ruled out, no terminal vertex/interleaved names claim, fixed ordinal types only. No motivational claim beyond theorem. |


### E: Inverse renewal

| ID | Disposition and basis |
|---|---|
| E1 | Clarify b universal for every degree above it, cite earlier dichotomy proof. |
| E2 | Explicit predicate A; diagonal evaluation yields a fixed q with h≥[q⊕r], hence w∨d(r) qualifies for every w≥[q]. |
| E3 | Define C subset of full fiber; upwardness and nonemptiness; P fixed per chosen parameters, extra conjunction only with fullness. |
| E4 | State separate b′ formula, no upwardness, representative refers to real names. |
| E5 | Monotone operator and induction, fixed point itself witness. |
| E6 | Successor removal, two rank inequalities, invariant cofinal property and cone theorem, per-degree exceptional set. |
| E7 | Ordinal constancy, independent interleaving law, Fubini at arbitrary high starting w, no stronger fixed-label premise. |
| E8 | Intersect thresholds/cones, containment via x≥c and H(x)=w∨d. |
| E9 | Apply increased b and least f-value, 2⇒3 nonempty via P. |
| E10 | U≠M from ordinary majority above p, eventual stability via finite slice, all bounds for stronger experiment. |
| E11 | Define interleavings, eligible histories may depend on whole array; fix countable list before sampling. |
| E12 | Exact P assertion and quantified n, explicit extra hypothesis in part 4. |
| E13 | Inductively w_n≤a_n; condition on fixed prefix, countably many eligible degrees, fresh row versus complete tail use, Fubini. |
| E14 | Explain upper equation, class meet and atom degree meet; recovery reflects order. |
| E15 | Explicit antecedents of inverse-base result at w/c_i, out-of-order exclusions, countable label nullity. |
| E16 | State stronger inherited root hypothesis first, name MLR^p and fixed label; only weakly-3 avoidance used. |
| E17 | Quantifiers on real C and fixed root; any label name works by Turing equivalence after adjoining p. |
| E18 | Existing complexity computation verified; make fixed-C majority and Borel Fubini explicit. |
| E19 | Effective closed section upper approximation; countable program pairs and universal coin mixture transport nullity. |
| E20 | Actual root fixed at particular v; not merely a typical label. |
| E21 | Standard Borel observation space, real-valued readouts measurable in completion, tree and measure fixed before path. |
| E22 | Explain composition with p and recovery improvement. |
| E23 | Explicit conditioning on positive recovery; greatest computable degree and singularity only after restriction. |
| E24 | Spell out cancellation of root at v_{n+1}, transfer through domination to observation law, induction. |
| E25 | Positive probability class/atom principle, dominated common part forces identical degree sequence. |
| E26 | Borel degree comparisons, Lebesgue decomposition canonical carrier, conditional pushforward domination, normalization. |
| E27 | Fixed stronger-bound experiment before array, joint probability over names with a.s. label equality. |
| E28 | Name witness law, fixed interleaved tail computation, edge inequality, atomic version and tail projections. |
| E29 | Infinitely many eligible members by theorem, enumeration and subtree avoidance, topology. |
| E30 | Scope in ordinary probability/path language without invented strategy. |
| E31 | First two cryptic headings revised; latter two already precise. |
| E32 | Rejected: equation group starts with actual A.4.22, not prior theorem; no locator change. |


## The 18 old partial resolutions

- 1.2 (Abstract): a now explicitly bounds proper lower rows; record encodes ordered degrees.
- 1.3 (README): same fixed cutoff, inverse input degrees explicitly named.
- 1.5 (README/overview): replaces hidden-base/generic-cut jargon with the actual presentation y=c∨[G], generic over a name of c, and keeps pre-decomposition choice.
- 1.10 (opening): a now tied to proper lower rows, and cross-pair statement preserved.
- 2.5 (appendix introduction): cutoff a, cross pair joining to h and encoded pair, ordered pair recovery, no invariant selection. Also repaired new broad summary statements here.
- 2.6 (problem index): exact labels d(r), bound k_b, two disjoint countably infinite lists and ordered cross-pair recovery.
- 3.39 (mixed-supporting:276): verified the event has positive probability before cylinder selection; name the density theorem on the coin tape, as asked. No new hypothesis.
- 3.46 (cuts-replacement:31): verified literal missing backslash before qquad; add it. Ambient theory was already fixed.
- Old 3.16: explicit dualities of full measure and comeagerness with positivity/nonmeagerness of complement, induction through nested Borel section quantifiers. This is proof exposition only.
- Old 3.25: if final category letter has an earlier fair letter, alternating word implies the immediately preceding step was fair, providing a random predecessor of that preceding degree and thus attainment of greatestness. Added.
- 5.10: Clarify trace multiplicity-one/commuting right translations, evaluation at identity. Coefficient maximum over convex hull occurs at a root; uniform character values remove group dependence, uniform-continuity Riemann averages handle unbounded prime l, compact rotation finite remainder. No altered constant or bound.
- 5.12: Verified actual record condition `[W_j]≤w`, `W_j=B⊕T_j°`, and marginal w≥c. Explain B,C computation explicitly. Existing null-section assertion is already correct, no need redo.
- 5.14: State goodness depends on fixed sufficiently high b and its conull domain. Existing proof uses equality of same inverse join at two tapes with same label. Numerical weights are not invariant; no one conull set for all b.
- 5.17: Distinguish universal sublaw ν_(E⊕v) from unsubscripted representing law ν. This is a notation recall only. Sampling step now correctly cites preselected lookup code and hardwired piece index.
- 5.18: Name exact diagonal predicate and bound c joined with [r]; take k_b≥c,[p], so k_b∨d(r) exceeds c∨[r]. No changing order of quantifiers.
- 5.5: Full events pull back to a cone by threshold + label image, hence both ultrafilters equal.
- 5.19: Recall C_a and K_a in Chapter 8, algebra only for x≥b.
- 5.25: Clarify prior from mixture of whole record experiments, not atom on sampled records; original suggested claim rejected.
