# Corollary 3.2.4 · Sharp multiplicities

**Conditional component.** The ordinary endpoint has a caller-supplied binder `up : CE.ColorCopy`. The separately reported `OnePrinted.lean` with SHA-256 `812ce21b9e61c37a52b567830219e81dfb767b0251a9ffc48a05bee4c9aa081f` was unavailable as an import. No protected finite counting proof was available with a verified source and declaration to apply. See the [complete proof index](../../Recent-coverage.md) for the final result.

## Checked scope

The [printed corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L314-L353) is `ce:thm:rainbow`. The proof continues through line 353. The two readings are at lines 14–28, the shapes and free blocks at 47–71 and 169–185, the same-copy classifier at 193–257. The TeX blob is `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`.

The checked ordinary endpoint is `IU324.sharpMultiplicity_ordinary` at [SharpMultiplicities.lean, line 831](src/SharpMultiplicities.lean#L831). Its exact type and the five input definitions appear in [checked.log](receipt/checked.log). For positive n it uses the maximum of choose(2^j − 1 − j, n − j) for 1 ≤ j ≤ n, including the first six values, the pairs and triples claim and the quadruple example. The least bound quantifies over arbitrary target sets and permitted colorings. The family theorem has one copy for the entire countable family, including different arities and targets.

* Lines 22–154 use unordered sets of cardinality n. Countability of the ordered presentations handles all permutations. Infinite pools occupy every closed column. A separate supply indexed by the bits of a binary real varies identified columns, contradicting countable fibers while retaining distinct rows.
* Lines 155–312 identify all nonempty-index intersections with inverse images of proper principal filters, transport those filters, and apply the imported mixed equality classifier to tagged answers. The Borel test on valid tuples extends by a separate invalid value.
* Lines 313–390 prove Borel equality and **finite fibers on the entire original carrier** for the fixed intersection-family coloring without any of the five inputs. Lines 395–485 relate fibers to generator sets and give simultaneous upper bounds.
* Lines 487–593 start with any injective map from X to X with a Borel lift on representatives of X. Only the new local parameterization has a shape condition. The closed-column and disjoint-block arguments prove the two meet laws. Lines 594–751 keep every Venn cell infinite before and after both maps and transport all generators into one fiber inside the original image. Lines 752–861 prove minimality and the small-arity consequences.

## Inputs still to bind

1. `CE.ColorCopy` is the distinct-argument binary test specialization of §3.1.1, consumed by the existing `CE.eqcanon_of_colorCopy` at line 1676. The [ordinary source](https://github.com/shalunov/math/blob/21b297b0a1a54ae3f0ae92c1385e09e73a115425/invariants-and-universality/lean/preserved-codex/321-scoped/finite/CanonicalEquivalences.lean) has Git blob `6e63b0f42bc9afddbffbb2aefaf56f009c59eca5`.
2. `IU324.UnaryFree` is the free-block specialization of §3.1.1 for one Borel-liftable unary list. It requires disjoint blocks indexed by finite supports and a local copy. It assumes no intersection law.
3. `IU324.CountBound` must give an embedding of the n-element generating families of a finite Z into Fin (R n). `IU324.CountExtremal` must give an embedding in the opposite direction with size choose(2^j − 1 − j, n − j) for j countable rows with every Venn cell infinite. `IU324.InitialValues` is the equality of the first six values with [1, 1, 1, 4, 11, 55]. These are requested ports to the pre-existing arithmetic and finite-family results. The names are local propositions, with no claim of prior declaration names or signature compatibility.

## Internal reading

[Internal324.lean](src/Internal324.lean) proves only the model-side thinning step of the same proof. It uses [three public foundations](https://github.com/shalunov/math/tree/0b96594e055c3aa0755a292417ea6318c9724f24/invariants-and-universality/lean/preserved-codex/822) for the membership language, ZF schemes and internal games. The three Git object hashes are in [pins.txt](receipt/pins.txt). No other numbered theorem from that directory is imported. Determinacy quantifies over coded payoffs and strategies in the structure.

`IU324.Internal.thin_family` applies a single prior unary specialization to an internally well-ordered set of internal maps. `thin_arbitrary` constructs the singleton order for the given internal injection. ZF separation constructs the intersection of every nonempty internal finite family of parameters. Closed columns yield the local equality and unique disjoint supports yield the output equality. [internal.log](receipt/internal.log) records their types. The quantified carriers H and X must satisfy the displayed internal definitions. The first prior-theorem input is `IU324.Internal.PriorUnary M`. No internal family classifier, quotient faithfulness, generator counts, full sharp witness or internal numerical endpoint is claimed. The ordinary theorem cannot supply those model-side steps.

## Public replay inputs

The exact four book inputs are recorded in [public-inputs.tsv](public-inputs.tsv). They are already published at the listed paths, and are not duplicated here. Source and verification reports are unchanged. For any replay use the cited Lean and Mathlib versions, mount those exact four source blobs under their nominal module names, and use the explicit compiler and fresh-kernel invocations in [the ordinary receipt](receipt/checked.log) and [the internal receipt](receipt/internal.log). Only these scoped results have been checked; publishing did not rerun either.
