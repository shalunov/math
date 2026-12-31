# Kechris–Wolman Problem 5.3

**Both answers are negative.** For every dense null Gδ set B in Cantor
space with normalized fair Haar probability, neither of the two specified
fields admits a Borel E₁-invariant countable uniformization.

The statement follows [Invariant uniformization, §1.4](https://arxiv.org/pdf/2405.15111v3#page=7)
and [Problem 5.3](https://arxiv.org/pdf/2405.15111v3#page=47).
The monograph proof is [inv:onefail, lines 2008–2025](https://github.com/shalunov/math/blob/cc47a8e7/invariants-and-universality/Source/InvariantChoice.tex#L2008-L2025).
The E₀^ω question on the following page is a separate entry in the
monograph's problem index.

## Use

```lean
import KW53.Problem
open InvariantsUniversality.KechrisWolman
#check problem_5_3
#check problem_5_3_full
#check E1_large_section_counterexamples
```

* `problem_5_3 B hd hg hn` gives both nonexistence statements from density,
  Gδ and nullity alone. `Check.lean` tests the result directly with the
  paper's quantifiers on binary sequences, without using local predicates
  in the client statement.
* `problem_5_3_full` also gives Borelness, invariance under eventual equality
  of entire rows, measure one for every first-field section and residuality
  for every complementary section. `E1_equivalence` and `E1_borel` check the
  base relation.
* `E1_large_section_counterexamples` constructs the required witness using
  `dense_null_Gδ_exists`. The proof uses ordinary classical Lean with no
  determinacy hypothesis.

## Proof

`KW53.Fields` defines Q by quantifying over every row eventually equal to
the given one. `Q_iff` identifies it with membership of the bitwise sum
in the intersection of all finite-flip translates of B. The intersection
is Borel, null and residual. Countable intersection after translating by
each row proves the claims about the sections.

`KW53.Rows` codes a sequence of rows by pairing two natural number indices.
For a fixed n, adding an independent tape to just row n produces another
E₁-equivalent input. The range of the list is unchanged. For every fixed
input the sum test on that row therefore holds for every listed value
on a residual set of translations, and fails for every listed value on
a conull set. The proof swaps the two quantifiers by Kuratowski–Ulam and
Fubini respectively, then translates back using the involution. This
implements the printed conditioning step without requiring any list slot
to be invariant. Intersecting over n preserves both conclusions.
`KW53.Problem` takes a witness input in each case. At the residual
witness even the first listed point cannot lie in P. At the conull
witness it cannot lie in the complement.

## Verification

Use the Lean binary and matched compiled roots on PATH and LEAN_PATH
as identified in `receipts/Inputs.txt`. The two direct book imports are
`PrintedClassHitTestIncidence843` and `TauKU`. All existing objects were
reused. `receipts/Book.sha256` gives hashes relative to the retained
upstream project, `KU.sha256` relative to the RK applications project,
and `MathlibPin.sha256` relative to the parent of upstream.
The archive includes only new source, verification instructions and
receipts. Run `./verify.sh` with those dependencies available. It compiles
three new modules with warnings as errors, checks the literal client,
validates 25 named axiom reports and runs three scoped stock kernel replays.
These replays use existing imports. The complete book was not replayed.
