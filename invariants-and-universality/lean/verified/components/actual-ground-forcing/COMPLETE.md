# One ground, one forcing preorder, supplied generic filters

Import `IUActualGround` and open `IUActualGroundForcing`. The frozen core module
`IUActualGroundForcing` needs only ZFC.Basic and ZFC.Rank. The complete import
adds the measurable-space development through Constructions.BorelSpace.Basic.
The printed application is [the construction of the maps in lines 38–47](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-main-random.tex#L38-L47).

## Consumer interface

With `P : InternalForcing M`, smaller conditions are stronger, and `P.le p q`
tests actual membership of the Kuratowski pair in the internal order code.
`P.down` gives transitivity of M. `Generic P G` includes meeting dense subsets
coded in M. Neither a model nor a generic filter is constructed here.

| Result | Meaning |
|---|---|
| `mem_val`, `mem_extension`, `extension_transitive` | Literal valuation and extension membership, and closure under elements |
| `val_checkName`, `val_genericName` | Evaluation at a nonempty set of conditions, without a greatest condition |
| `ground_atomic_eq`, `ground_atomic_mem` | Both directions of atomic generic truth for arguments in M |
| `ground_table` | The actual relation belongs to M, is contained in the carrier square, and works for every supplied generic filter |
| `same_extension_reader` | For G and H on this one stage with equal extensions, H belongs to M[G] and a particular ground name gives a table reading H from G |
| `countable_ground_readers` | For externally countable M, one enumeration and a countable family of total Borel maps serving all such pairs |

For instance, in a context with `hM : ModelsGround M`, `hG : Generic P G`,
`hτ : τ ∈ M`, and `p : P.Conditions`, the proof
`(ground_table P hM hτ).2.2 G hG p` has type

```lean
p.val ∈ val P G τ ↔ ∃ q ∈ G, ZFSet.pair p.val q.val ∈ groundMembershipTable P τ
```

## Internal semantics

`IUMembership` defines syntax with de Bruijn indices and the relational
interpretation `Formula.Realize` over actual elements of M. The ordered pair
abbreviation expands through the membership-only predicate `BaseFormula.Ordered`.
`IUFragment` lists all twelve closed sentences and proves the conversion from
`ModelsGround M` to the finite hypotheses used by the proofs. Only the first
four sentences are needed for `GroundBase`.

* Pairing, Union, internal Power Set and Separation for Cartesian product.
* Four Replacement instances for least partial check graphs, values, reversed
  entries and domains. Each use proves the required existence and uniqueness.
* Four Separation instances for certified equality triples, the two decision
  predicates and the formula selecting table entries on a supplied bound.

`IUCheckGround` builds a least graph by membership induction, collecting
the unique smaller graphs and adjoining the root. Its projected domain
gives a transitive cover in M. `IUInternalEq` uses positivity of the joint
atomic recursion. A relation R certifies a triple if it contains the triple
and every triple in R meets the two inclusion clauses with child witnesses
in R. The internal formula asks for such an R in M. On a transitive cover
A, Separation collects certified triples inside the carrier times A².
That relation certifies its entries. Adjoining one more supported triple
works by positivity. Induction on the maximum of the two ranks proves
equivalence to the external recursion in both directions.

`IUAtomicTruth` isolates the two dense sets used by the filter argument.
`IUDecisions` constructs both codes and proves their exact meanings.
`IUTable` constructs the table using the check graph of the carrier and
Separation. `IUGroundProducer` then applies atomic truth to a check name.
No filter is a parameter of the internal formulas.

## Countability and scope

`IUGroundRead` defines the set map and its numbered Boolean tape version.
A repeated condition is selected when any one of its occurrences is positive.
This convention defines a total map also on inconsistent tapes. The preimage
of each positive query is a countable union of positive cylinders.
`exists_numbering_of_groundPower` uses only external countability of the
ground subsets of P and singleton closure. Countability of all the ground
tables in the packaged corollary uses external countability of M.
The later generalization of the whole printed theorem is outside this producer.
There is no claim about moved forcing notions, converse extension equality,
preservation of cardinals, omission of reals or nonuniversality.

## Exact source and original verification

This package adds the completed shared interface to the already published exact `IUActualGroundForcing.lean`. Select this single existing source owner and build the [thirteen modules](modules) in the recorded order. The original [source checksums](sources.sha256), [Mathlib pins](pins.json), [audit](receipts/audit.log), [strict and export check transcript](receipts/build-public.log), and [default](receipts/leanchecker.log) / [paranoid](receipts/leanchecker-paranoid.log) kernel receipts are preserved. The original export's digest is `ac846c76117a5b8356ed645977b39435ed747009d4378af6ba3d77d8528c95ae`; the bulky export is not duplicated. The original command transcript redacts local paths; original SHA-256 `e256667769db02c76decb0ea37d4f54ee4531b18368246581c6aa9d44b6cb03a`.

This source proves the atomic reader and ground-table results in the stated supplied model/forcing/generic setting; it does not assert that such a ground or generic exists, a forcing theorem for arbitrary formulas, or completion of a numbered book claim.
