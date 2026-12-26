# Theorem 15.7.1 · Interval obstructions as an identity test

The endpoint [interval_identity_test](src/IU157IdentityTest.lean) proves the entire numbered statement for arbitrary sets of equations in five cases. The full Lean name is `IU.Root.Ch17.JointGroups.Boundary.Olive.interval_identity_test`. It has no hypotheses about forcing, cardinal arithmetic, a missing producer, or an abstract closure property of the guest class.

The [source](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L1320-L1418) gives the definitions on lines 1320–1342, the theorem `uni:mbo:olive` on 1344–1350 and its proof on 1351–1399. The linked printed excerpt also includes the following unnumbered discussion of finite certificates for context. The decision procedures in that discussion and Corollary 15.7.2 are outside the numbered theorem.

## Statement and interface

[IU157Obstruction](src/IU157Obstruction.lean) contains the shared interface in namespace `IU.Root.Ch17.JointGroups.Boundary.Olive`. Each `Tests L n` holds actual Mathlib first-order formulas on two or three blocks of `Fin n` variables. `Tests.QF` imposes the syntactic predicate `IsQF`. `Tests.FiniteDiagrams` uses the published `IntervalRealizes` from the one-interval modules. A square Boolean table supplies all entries strictly above the diagonal. Lifting the finite index type only aligns universes. `Tests.Strong` uses the published `IntervalExclusion` for H. `Tests.Weak` adds the three zero edges ac, ad, cd to forbid H⁺. `StrongQF`, `WeakQF` and `WeakFO` quantify over a single fixed arity and a single fixed set of tests for the class. The last predicate is provided for reuse with arbitrary formulas.

The [signatures](src/IU157Languages.lean) and [classes](src/IU157Classes.lean) interpret the original §15.6 equations directly. The original law predicates quantify over all models of the chosen equations in the given universe. The five conjuncts of the endpoint use the following types.

| Guest | Published law | Unrestricted host |
| --- | --- | --- |
| `groups E` | `GroupLaw E` | `allGroups` |
| `lies K E` | `LieLaw E` | `allLies` |
| `rings E` | `RingLaw E` | `allSemis` |
| `algebras K E` | `AlgebraLaw E` | `allSemis` |
| `semis E` | `TripleLaw E` | `allSemis` |

For each fixed variety the fields of `Classification` give all three equivalences. In `intermediate`, H is any class containing the guest reducts and contained in the unrestricted class. Realization still takes place in guest reducts. The conclusion includes both strengths of exclusion in H and weak exclusion in the full guest language. The `strong_internal` field gives the strong full-language witness for use in model-companion transport.

## Proof

* **(i) to (ii).** [IU157Witnesses](src/IU157Witnesses.lean) proves that concrete quantifier-free formulas have exactly the §15.6 test semantics. [IU157Forward](src/IU157Forward.lean) applies the published zero-run and cube realizations and exclusions. The two exceptional cases use `GroupThree.transfer` and `LieEngel.transfer`. The associative cases use the nine-entry tuple in the bare multiplication language. No size bound is needed for finite diagrams.
* **(ii) to (iii).** [IU157Restriction](src/IU157Restriction.lean) translates formulas along the language map, proves preservation of syntax and truth in a reduct, and restricts exclusion to guests. The same transport treats every intermediate class.
* **(iii) to (i).** The proof in [IU157Converse](src/IU157Converse.lean) is a finite argument. It bypasses the passage to an inner model and its forcing extension. [The proof note](Finite-proof.md) gives the construction. [IU157Mixers](src/IU157Mixers.lean) discharges every algebraic requirement in each original signature. The kernel checks the argument uniformly for arbitrary fields and arbitrary equational theories.
* [IU157WeakInterval](src/IU157WeakInterval.lean) is a separate helper for the printed reflection step on lines 1389–1396. It derives H⁺ under the stated long-diagram and ladder assumptions. The endpoint does not import or need this helper.

## Original verification

The [exact source selector](source-order.tsv) lists the 252 previously published source paths verified unchanged by Git blob at the producer's pinned revision; the last 16 rows select the exact added checked modules. This includes the optional independent reflection helper but the whole theorem does not rely on that helper. The [original finite proof note](Finite-proof.md) describes the converse without forcing. The original [strict output](receipts/strict.log), [named kernel replay](receipts/named-kernel.log), [separate terminal replay](receipts/terminal-kernel.log) and [axiom inventory](receipts/axioms.log) ran in stock Lean 4.35.0 with pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The checked endpoint has only the three standard Lean axioms. The original [endpoint audit](receipts/audit-public.log) redacts only one local path; original SHA-256 `86ea7c605ff319ec8919cc5df60efbaf065b5f5e2209cd1049e85c20608579f2`. [Printed crosswalk](crosswalk.tsv) records the scope. No previously published module is duplicated.
