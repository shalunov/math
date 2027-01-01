# Invariants and Universality: count and scope

**89 full distinct answers to open problems; 25 partial or restricted answers.** This is a conservative count of answers to publicly documented questions (including papers, preprints and MathOverflow posts), not a theorem count or a claim of publication priority. A full answer resolves the cited question in its stated setting. A partial answer proves a restricted case, an individual clause, or a precise result under additional assumptions. Prior-only deductions and overlapping formulations are recorded separately, not counted twice. The [book’s problem index](Invariants-and-Universality.pdf#nameddest=chapter*.3) links sources to the proofs and their applications; the [Lean proof index](lean/Recent-coverage.md) links numbered theorems to their formal statements.

- **F:** a distinct established question answered in the stated setting, beyond a direct prior-only deduction.
- **P:** an answer from earlier results or a direct deduction from prior machinery.
- **D:** a duplicate, specialization, or corollary absorbed in the conservative count.
- **S:** a scoped result, an individual clause, or a related formulation not counted as a complete source question.
- **U:** not resolved by the book.

The table has 89 F, 11 P, 5 D, 25 S, 1 U rows. P records an answer already following directly from prior work; D records a formulation subsumed by another counted answer here; S records an independent but incomplete answer to its own source formulation. MO denotes MathOverflow; LMSW denotes Larson, Miller, Steprāns and Weiss.

### Three examples of the counting convention

- [Calderoni–Motto Ros, Question 4.5(6)](https://arxiv.org/pdf/2506.08217v1#page=20) asks whether eventual equality of sequences of reals can be Borel reduced to an idealistic analytic equivalence relation. Their definition assigns a proper σ-ideal to each class and requires the countable chain condition (there is no uncountable family of pairwise disjoint positive sets). Theorem 2.5.1 proves the stronger collapse-to-one-class result for eventual equality and its countable power. Corollary 2.5.2 gives the requested obstruction. This also answers [Clemens, Question 3.1](https://arxiv.org/pdf/2006.00162v2#page=9) under the convention with the chain condition, but does not cover the alternative definition omitting it. The ledger therefore counts Calderoni–Motto Ros as F and Clemens as S, rather than as a second full answer.
- [Shani’s question following Definition 4.18](https://people.math.harvard.edu/~shani/Papers/countable-products.pdf#page=19) asks about starred pointwise countable product (PCP*) presentations: Borel restrictions of countable products of Borel equivalence relations with countable projections of each equivalence class onto each original coordinate space. Corollary 9.4.6 constructs such a relation not Borel reducible to Shani’s relation EΠ, which compares the ranges at every level of iterated enumerations of representatives. It answers that specific question, not a broader conjecture about all product relations.
- The smooth-fiber theorem for countable products gives a positive reduction result when each inverse-class relation is classifiable by reals. The contrasting example fixes the base as E₃ (the countable product of eventual equality of bit sequences) and the inverse-class degree as E₀ (eventual equality of bit sequences). These complementary results are not another full answer to the general product-space conjecture attributed to Zapletal, which [Shani had already refuted](https://doi.org/10.4153/S0008439525000463).

The problem index is organized by topic. Entry identifiers (such as V-01) and TeX proof labels (such as `ls:idealprime`) are stable lookup keys, not mathematical classifications. The preceding identifiers were retained to preserve existing links; gaps in their sequence are not missing problems. The TeX label prefixes primarily identify the book topics: ls (least supports), ce (canonical equivalences), ind (independent classes), tf (transfinite jumps), ar (arity or homogeneity), inv (invariant choice), geo (measure extensions), uni (universality), end (common solutions), and edxi/edxii/edxiii/edxiv (appendix source modules), newmartin and martin:new (mixed extensions and inverse families). The [source map](Source/README.md) identifies the current modules. Appendix A contains separately located numbered results; for example A.4.4 is the fourth numbered result in Appendix A, Section 4. The Book result column gives a printed result number when no section sign precedes it; § indicates a section or subsection, and the text specifies any unnumbered application. The Class column records the counting decision for each cited formulation. Rows V-50, V-51 and V-53 concern distinct questions of the same source answered by one result; V-94 and V-95 likewise count distinct questions answered by one construction. This is a count of questions, not distinct proofs. The U row V-82 cites a related result, not an answer. The linked book problem index is the primary source-and-proof locator (versioned preprint links identify the cited formulation); this table explains counting and avoids duplicating the bibliography.

| Entry | Class | Source wording or locus | Book result | Stable proof label |
| --- | --- | --- | --- | --- |
| V-01 | F | Shani 1.10 | 3.7.1 | `ce:thm:shani-filter` |
| V-02 | F | Shani 1.11 | 5.1.2 | `ind:test` |
| V-03 | F | Shani 1.12 | 4.4.3 | `tf:stabilizer` |
| V-04 | F | Shani Conj.~1.25 | 4.4.1 | `tf:spectrum` |
| V-05 | F | Shani 1.30 | 4.3.2 | `tf:prime` |
| V-06 | P | Shani 1.31 | 4.3.2 | `tf:prime` |
| V-07 | S | Clemens 3.1 | 2.5.1 | `ls:idealprime` |
| V-08 | F | Clemens 3.3 | 2.4.1 | `ls:thirdpower` |
| V-09 | F | Clemens 3.4 | 2.3.4 | `ls:cor:resamplebudgets` |
| V-10 | F | Clemens 4.4 | 4.4.2 | `tf:product` |
| V-11 | S | Clemens 5.3 | 4.5.10 | `tf:arrows` |
| V-12 | F | Clemens 6.1 | 3.4.1 | `ar:arrow` |
| V-13 | D | Clemens 6.2 | 3.4.3 | `ar:clique` |
| V-14 | F | Clemens 7.2 | 4.9.3 | `jp:jump` |
| V-15 | F | Clemens 7.3 | §4.4.3 | `tf:partition` |
| V-16 | P | Clemens 9.1 | 4.8.2 | `prop:clemens91` |
| V-17 | F | Chan--Meehan 20.4 | §3.2 | `ce:jonsson` |
| V-18 | F | Kechris--Wolman 1.13 | 9.6.1 | `inv:conflict` |
| V-19 | F | Kechris--Wolman Conj.~1.15 | §9.1, after Theorem 9.1.1 | `inv:counterex` |
| V-20 | F | Kechris--Wolman Rem.~4.28 | §9.8 | `inv:doublelarge` |
| V-21 | F | Kechris--Wolman 5.3 | §9.3 | `inv:onefail` |
| V-22 | F | Kechris--Wolman \S5, $E_0^\omega$ | 2.1.2 | `ls:cor:rchoices` |
| V-23 | D | Kechris--Wolman, after Prop.~5.7 | §9.1, after Theorem 9.1.1 | `inv:counterex` |
| V-24 | F | Kechris--Wolman 2.13 | 9.2.2 | `inv:kw213` |
| V-25 | F | Lutz--Siskind Q4 | §8.3 | `inv:rkunique` |
| V-26 | F | Lutz--Siskind Q6 | 8.8.2 | `inv:t:upper` |
| V-27 | F | Jaffe Conj.~1.1 | Application after 10.6.2 | `inv:jaffe:equivalence` |
| V-28 | F | Anton, MO 418905 (2) | 11.4.5 | `geo:c:anton` |
| V-29 | F | Carderi--Le Maître 3.29 | 14.6.3 | `tr:reconstruct` |
| V-30 | F | Hoareau--Le Maître 2 | 14.6.5 | `tr:patch` |
| V-31 | F | Hoareau (2025), p.~5 | 14.6.5 | `tr:patch` |
| V-32 | F | Uzcátegui 9.19 | 18.5.3 | `end:orthogonal` |
| V-33 | P | Uzcátegui 9.23 | 18.5.1 | `end:separation` |
| V-34 | D | Guevara 10.16 | 18.5.3 | `end:orthogonal` |
| V-35 | F | Lipecki (2013), 13.1 | 11.8.3 | `geo:t:hilbert` |
| V-36 | F | Lipecki (2013), 13.2 | 11.5.1 | `geo:t:best` |
| V-37 | F | Lipecki (2013), 13.3 | 11.8.2 | `geo:t:weight` |
| V-38 | F | Lipecki (2013), 13.4 | 11.7.1 | `geo:p:join` |
| V-39 | F | Lipecki (2013), 13.5 | 11.7.2 | `geo:t:sigma` |
| V-40 | F | Lipecki (2013), after Prop.~4.6 | §11.8 | `geo:q:section` |
| V-41 | D | Lipecki (2013), Rem.~11.8 | 11.7.2 | `geo:t:sigma` |
| V-42 | F | Lipecki (2013), after Thm.~12.11 | §11.7 | `geo:q:pure` |
| V-43 | F | Lipecki (2013), after Thm.~14.7 | §13.A | `geo:q:products` |
| V-44 | F | Lipecki (2015), after Ex.~2 | §11.2 | `geo:q:weight` |
| V-45 | F | Lipecki (2017), after Ex.~1 | 11.2.3 | `geo:c:ideal` |
| V-46 | F | Lipecki (2018), after Prop.~3 | 11.8.4 | `geo:t:boundary` |
| V-47 | D | Lipecki (2018), after Thm.~$3'$ | §11.8 | `geo:q:principal` |
| V-48 | F | Lipecki (2018), after Thm.~4 | §11.8 | `geo:q:superatomic` |
| V-49 | F | Lipecki (2018), after Prop.~6 | 11.8.5 | `geo:p:order` |
| V-50 | F | Lipecki--Losert--Spurný, Q1.2 | 13.A.2 | `geo:c:lls` |
| V-51 | F | Lipecki--Losert--Spurný, Q3.1 | 13.A.2 | `geo:c:lls` |
| V-52 | F | Lipecki--Losert--Spurný, Q3.2 | 13.A.1 | `geo:t:product` |
| V-53 | F | Lipecki--Losert--Spurný, Q3.3 | 13.A.2 | `geo:c:lls` |
| V-54 | F | LMSW 5.2 | 16.4.3 | `uni:answers` |
| V-55 | F | LMSW 5.6 | §16.3.1 | `uni:idx:56` |
| V-56 | F | LMSW after Cor.~6.13 | 16.3.4 | `uni:lmsw56` |
| V-57 | F | LMSW 7.8 | §16.4 | `uni:idx:78` |
| V-58 | F | LMSW 7.10 | 16.4.3 | `uni:answers` |
| V-59 | F | LMSW Rem.~7.13 | 16.2.2 | `uni:shift` |
| V-60 | F | LMSW 7.17 | 16.4.4 | `uni:regressive` |
| V-61 | F | Shkarin 4 | 17.9.6 | `uni:shkarin` |
| V-62 | F | Shkarin 5 | §17.9.2 | `uni:idx:shk` |
| V-63 | S | Megrelishvili 4.6(2) | §17.9.2 | `uni:idx:meg` |
| V-64 | S | Shelah 1973, p.~263 | 17.7.2 | `uni:val:mixed` |
| V-65 | F | Bing--Bledsoe--Mauldin, MO 258842 | 16.1.3 | `uni:mbb:equiv` |
| V-66 | F | Rosłanowski--Shelah, pp.~63--64 | 11.12.1 | `geo:t:spectra` |
| V-67 | F | Głąb--Lichman--Pawlikowski, \S2.7 (1) | §11.12 | `geo:q:GLP` |
| V-68 | F | Głąb--Lichman--Pawlikowski, \S2.7 (2) | §11.12 | `geo:q:GLP` |
| V-69 | F | Kumar, \S1.2 and MO 209894 | §11.12 | `geo:q:kumar` |
| V-70 | F | Khezeli, MO 491880 | §11.12 | `geo:q:kernel` |
| V-71 | F | Khezeli, MO 491933 | §11.12 | `geo:q:kernel` |
| V-72 | P | Clemens 7.1 | §4.4.3 | `tf:firstlimit` |
| V-73 | P | Clemens 7.8 | §4.4.3 | `tf:firstlimit` |
| V-74 | P | Clemens 7.9 | §4.4.3 | `tf:firstlimit` |
| V-75 | S | Clemens 7.5, second | 3.5.3 | `pins:arrows` |
| V-76 | S | Clemens 7.7, category | 3.5.5 | `pins:drop` |
| V-77 | S | Lutz--Siskind 5 | §8.3 | `inv:bairecase` |
| V-78 | S | Clemens 7.4 | 3.5.3 | `pins:arrows` |
| V-79 | S | Clemens 7.5, first | 3.4.4 | `ar:host` |
| V-80 | S | Clemens 7.6 | 3.5.1 | `pins:bound` |
| V-81 | S | Clemens 7.7, pairs | 3.5.4 | `pins:classifiable` |
| V-82 | U | Clemens 3.2 | 2.4.2 | `ls:thirdorbit` |
| V-83 | S | Shani 1.26(2) | 4.6.2 | `tf:forestproduct` |
| V-84 | S | Chan 4.11, 4.12, 4.14 | 6.2.1 | `quot:thm:qsum` |
| V-85 | F | Lutz--Siskind Q2 | 8.2.4 | `inv:c:zf` |
| V-86 | F | Lutz thesis Q9.20 | 8.8.3 | `inv:c:label` |
| V-87 | S | Spurný 1.1 | 11.8.2 | `geo:t:weight` |
| V-88 | S | Jaffe--Raban, \S1.3 | 14.4.3 | `tr:productmonge` |
| V-89 | S | Jaffe--Raban, \S1.3 | §10.5.2 | `inv:augmenting` |
| V-90 | S | Jaffe, \S1.4 | §10.6.1 | `inv:prescribed` |
| V-91 | F | Shani, after Def.~4.18 | 9.4.6 | `mr:shani-pcpstar` |
| V-92 | F | Kanovei, after Theorem~2 | 9.4.7 | `mr:kanovei-cone` |
| V-93 | P | Michalski--Rałowski--Żeberski Q1 | 4.7.2 | `egr:closed-null` |
| V-94 | F | Michalski--Rałowski--Żeberski Q2 | 4.7.1 | `egr:self` |
| V-95 | F | Michalski--Rałowski--Żeberski Q3 | 4.7.1 | `egr:self` |
| V-96 | F | Holy (2014), Q4.1 | 17.6.5 | `uni:val:holy41` |
| V-97 | F | Jaffe, \S1.4, intermediate duality | 10.6.1 | `inv:jaffe:intermediate` |
| V-98 | S | Jaffe, \S1.4, moment constraints | 13.3.1 | `geo:const-smooth` |
| V-99 | F | Jaffe, \S2.3, finite reads | 14.5.1 | `tr:jaffe:finite-reads` |
| VI-1 | F | Lipecki–Losert–Spurný Q1.3 | §13.A | `geo:q:lls-closed` |
| VI-2 | F | Shkarin 1999 Problem 6 | 17.9.7 | `uni:shkarin:torsionfree` |
| VI-3 | F | Kechris–Louveau strict interval, recorded by Clemens §3.2 | 9.4.8 | `mr:kl-interval` |
| VI-4 | F | Chan–Meehan Q20.3, both cases | 6.4.1 | `quot:thm:cm203` |
| VI-5 | P | Nutz–Wiesel Example 5.2, prior transport duality with a direct proof | 13.5.2 | `geo:t:entropy-envelope` |
| VI-6 | S | Chan–Meehan Q20.2, ternary and full Jónsson only | 6.4.2 | `quot:thm:cm202-ternary` |
| VII-1 | F | Calderoni–Motto Ros 4.5(6) | 2.5.2 | `ls:cmr45-6` |
| VII-2 | P | Jaffe §1.4, entropy regularization | 13.5.3 | `geo:t:jaffe-entropy` |
| VIII-1 | F | [Thomas Q3.22](https://sites.math.rutgers.edu/~sthomas/Popa2.pdf#page=11) | 10.7.4 | `new:dec:thomas322` |
| VIII-2 | S | [Thomas 2012, Theorem 3.4](https://ems.press/content/serial-article-files/29622#page=6) | 10.7.6 | `new:dec:thomas34` |
| VIII-3 | F | [Thomas 2012, Q3.6](https://ems.press/content/serial-article-files/29622#page=7) | 10.7.7 | `new:dec:thomas36` |
| VIII-4 | F | [Smythe, arXiv 5.4](https://arxiv.org/pdf/1810.04704v2#page=16) | 10.8.1 | `new:rand:all` |
| VIII-5 | F | [Smythe, arXiv 5.5](https://arxiv.org/pdf/1810.04704v2#page=16) | 10.8.3 | `new:rand:smythe55` |
| VIII-6 | F | [Dales--Plebanek 4.1(ii)](https://www.math.uni.wroc.pl/~grzes/papers2/2018_DP_SM.pdf#page=10) | 11.9.4 | `new:atom:dp41` |
| VIII-7 | F | [Marciszewski--Plebanek 4.1](https://www.math.uni.wroc.pl/~grzes/papers/wm_gp_ceofka_sent.pdf#page=7) | 11.9.6 | `new:atom:mp41` |
| VIII-8 | F | [Avilés et al. 3.4](https://arxiv.org/pdf/2109.00832v1#page=11) | 11.9.7 | `new:atom:av34` |
| VIII-9 | F | [Dales--Plebanek 4.5](https://www.math.uni.wroc.pl/~grzes/papers2/2018_DP_SM.pdf#page=12) | 11.9.8 | `new:atom:dp45` |
| VIII-10 | F | [Harangi--Niu--Bai Q2.4 and Conj. 6.16](https://arxiv.org/abs/2208.14899v3) | 16.5.1 | `new:entropy:formula` |
| VIII-11 | F | [Doucha 3.10--3.11](https://arxiv.org/pdf/1410.1380v4#page=40) | 17.10.1 | `new:host:doucha` |
| VIII-12 | F | [Antonyan 4.5](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=6) | 17.11.1 | `new:host:antonyan` |
| VIII-13 | F | [Darji--Matheron 4.12](https://arxiv.org/pdf/1512.01266v1#page=11) | 17.12.1 | `new:host:darji` |
| VIII-14 | F | [Grebík--Higgins 6.1](https://arxiv.org/pdf/2411.08797v1#page=13) | A.1.1 | `new:app:gh61` |
| VIII-15 | P | [Thornton 43, complexity conjecture](https://arxiv.org/pdf/2507.03972v1#page=13): already solved (Thornton, private communication); direct deduction from [Foreman–Rudolph–Weiss (2011), Theorem 7](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n3-p07-p.pdf#page=11); weakly mixing tower bases follow using Kunde. The stronger theorem specifying all positive integer root orders for outputs mixing of every order (A.2.2) is not included in the public-question count | A.2.1 | `new:app:thornton43` |
| Planar-host | F | Huynh–Mohar–Šámal–Thomassen–Wood, §7: planar maximum-degree-three case | 17.14.1 | `uni:val:planar-bounded` |
| Finite-planar-host | F | [Rotbart (2026), concluding question](https://arxiv.org/pdf/2612.19906v1#page=6): simultaneous linear numbers of vertices and edges for finite induced-universal hosts at fixed planar guest degree | 17.14.2(c) | `uni:val:planar-sharp` |
| Mixability | S | Wang (2015), Open Problem 6: negative to unconditional sufficiency, not a classification of sufficient extra hypotheses | §13.2 (unnumbered) | `geo:t:mix-projection` |
| Intervals | S | Chesher–Rosen, §7.1.2, (54): scalar finite-endpoint intervals and unrestricted independent latent law | 13.2.2 | `geo:t:interval-identification` |
| Minor-ideals | P | Georgakopoulos, Question 7.4: direct deduction from surface universality and finite excluded minors | A.3.1 | `new:app:cofinite` |
| XII-1 | F | [Sacks (1966), as stated in Walsh Question 6.3](https://doi.org/10.1017/bsl.2025.10137): no degree-invariant c.e. operator choosing an intermediate degree on every input | A.4.3 | `edxii:rr:main` |
| XII-2 | S | [Martin’s conjecture, Part I](https://arxiv.org/abs/2305.19646): exact finite-join spectra; the Part I implication requires cofinal countability of incomparable outputs (Borel lifts in ZFC); conditional exact inverse rectangles with proper-lower-degree recovery (ZF+AD+DC and the hypothesis that the degree map sends the cone ultrafilter to the law of the degree of a fixed real joined with a fair tape); conditional label recovery, conditional-class tests and projection of the predecessor record algebra (A.4.8–A.4.17, with the auxiliary double-jump bound), ordinal dichotomy and homogeneous ordinal fibers (A.4.18–A.4.21, ZF+AD+DC and the translated image law for $J$, no auxiliary jump bound), exact inverse paths from an upward set in the no-ordinal-change case (A.4.22–A.4.23), countable bound on root-reconstructing paths with the auxiliary double-jump bound (A.4.24), and a perfect family excluding common-lower reconstruction under both the auxiliary bound and no ordinal change (A.4.25) | A.4.4, A.4.7–A.4.25 | `edxii:pf:main`, `newmartin:rectangle`, `martinlabel:t:tables`, `martinjoint:t:unit`, `martinrank:t:main`, `martinrenew:t:count` |
| XII-3 | S | [Weiss’s conjecture, Grigorchuk case](https://arxiv.org/abs/2608.22565v1): pointwise hyperfiniteness under the scattered singular-ray condition, not for all actions | A.5.3 | `edxii:grig:main` |
| XIII-1 | S | [Martin’s conjecture, Part II](https://hexagonmath.org/2612.10924v1): first-jump domination criterion, interval dichotomy, and domination when, for cofinally many inputs, some hyperarithmetic oracle relative to the input has all its random reals random relative to the output under ZF+AD+DC; not full Part II, no Borel-priority claim | A.4.5, A.4.6 | `edxiii:fj:main`, `edxiv:lr:main` |
