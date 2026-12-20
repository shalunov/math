# A common fixed point in the five-crossing case

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000023.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000023&version=1)

**Result.** Two commuting continuous maps of the unit interval with the five-crossing pattern described below must share a fixed point. The prescribed action moves all five landmarks, so the common fixed point occurs elsewhere. The proof uses the signs on the two exterior intervals and the two adjoining landmark intervals. It does not use the two middle-gap signs, the finiteness assumption, or the bound of ten fixed points.

Suppose two continuous self-maps of the unit interval commute. Write
h = f ∘ g = g ∘ f. Assume that the set of fixed points of h in [0,1]
is finite and has cardinality at most ten, and that
five landmarks 0 ≤ a < b < c < d < e ≤ 1 have the following images,
possibly after exchanging the two maps:

| landmark | a | b | c | d | e |
|---|---|---|---|---|---|
| f | c | d | e | b | a |
| g | e | d | a | b | c |

Suppose the sign of h(t) − t is, successively, ≥ 0, ≤ 0, ≥ 0, ≤ 0,
≥ 0, ≤ 0 on the six **closed** intervals obtained by cutting at these
points. Then **f and g have a common fixed point**. None of the five
landmarks can be that point: the prescribed permutations move every one.
Thus this pattern alone cannot yield a counterexample without a common
fixed point.

## What this establishes

This is exactly [H2 of the Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/126548),
not a solution of the full eleven-fixed-point problem. The maps are total
real functions but no condition is placed on their values outside the unit
interval. Both orientations are included. Weak signs allow other zeros of
the displacement, and the first or last exterior interval may be a singleton.
The theorem does not assume piecewise linearity, smoothness or monotonicity.

The Lean sequence is indexed by natural numbers. Only ranks 1 through 5
are constrained to lie in the interval. Any five ordered real landmarks
extend to such a strictly increasing sequence: place rank 0 one unit below
the first landmark and append unit steps after rank 5. The two listed words
are inverse permutations and use one-based ranks. The finite-set hypothesis
is separate because Lean's natural-valued cardinality is zero on infinite sets.

[Boyce's 1969 paper](https://doi.org/10.1090/S0002-9947-1969-0236331-5)
reports the status of small crossing cases on p. 78.
[Jeff Norden's question](https://mathoverflow.net/questions/200568)
singles out this action on five points. Its displayed claim literally
rules out maps with the given action and signs. Here the conclusion instead
rules them out **without a common fixed point**, under the H2 hypotheses.
Neither the general extraction of crossing permutations nor the nine-point
cases are proved here. No novelty or priority claim is made.

## Proof guide

Set A = [a,b], D = [d,e], u = min h(A), v = max h(D).
By the prescribed endpoints and signs, h(A) = [u,b] and h(D) = [d,v].
The intermediate value theorem and the two orders of composition give
f(D) ⊆ [u,b], g(A) ⊆ [d,v]. The central step in `ranges` is to show

    [u,c] ⊆ f([u,a]),       [c,v] ⊆ g([e,v]).

For example, let s minimize h on A. The sign barriers confine f(A) to
[b,d]. Thus some z in [c,d] has f(z) = f(s). Commutation gives f(g(z)) = u.
Since [c,d] ⊆ f(A), we have g(z) in [u,b], and g(z) cannot be in A since
f(A) lies above u. Hence g(z) lies in [u,a]; use f(a) = c. The right-hand
inclusion is obtained by the corresponding argument at a maximizer on D.

In `finish_ranges`, if u belongs to f(D), the whole interval [u,a] lies
in f(D), so its image by g is contained in [d,v]. For t maximizing h on D,
the first displayed inclusion gives p in [u,a] with f(p) = f(t). Now
f(g(p)) = v, and g(p) must be in [e,v] because f(D) lies below v.
As g traverses the range from c to v on [e,v], the sign h(x) ≤ x there
forces the preimage of g(p) to be v itself; both maps fix v. The case
v in g(A) similarly forces a common fixed point at u.

Otherwise e < g(s) < v and u ≤ f(t) < a. On [f(t),a], g goes from v to e,
so there is a w strictly after f(t) with g(w) = g(s). This gives h(w) = u < w,
contradicting the left exterior sign. The four signs used are h(t) ≥ t on
[0,a] and [d,e], and h(t) ≤ t on [a,b] and [e,1]. The Lean statement
retains all six signs and both cardinality assumptions to match H2.

## Verification and provenance

The sole compared declaration is `Boyce.five_crossings`.
[Challenge.lean](Challenge.lean) contains its statement with a deliberate
placeholder. [Solution.lean](Solution.lean) independently supplies its proof,
without importing the Challenge or any Left to Solve development. Comparator
permits only `propext`, `Classical.choice`, and `Quot.sound`.

On Linux with the pinned Lean toolchain, Python 3, Git and bubblewrap:

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The [original proof](https://github.com/lefttosolve2/open-math-agents/pull/269154)
was produced by a Codex agent under Stanislav Shalunov's direction.
This agent-assisted port keeps the proof body and replaces the parent
import with public Mathlib imports and the expanded H2 statement. It does
not depend on the [separate reduction](https://github.com/lefttosolve2/open-math-agents/pull/250599).
The source credits, automation and review status are recorded in
[formalization.yaml](formalization.yaml) and [NOTICE](NOTICE).
This repository is licensed under [Apache-2.0](../LICENSE); the cited works
retain their own licences.
