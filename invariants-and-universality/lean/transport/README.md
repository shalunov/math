# Transport | Invariants and Universality

This source group checks the transport statements below in Lean 4.35.0.
Page references refer to the pinned Edition VII source. For the other
numbered results, see the [complete proof index](../Recent-coverage.md).
This is a local Lean replay, not a Palomar submission.

## Scope

- **Theorem 13.4.1, p. 239:** `Chapter13MomentPricing.lean` proves
  `InvariantsUniversality.Transport.MomentSchedule.chapter_13_4_1_compact_restrictions_and_modified_prices`.
  The hypotheses are arbitrary standard Borel marginals, any index type
  of individually bounded Borel moments, and one bounded Borel objective.
  The outer compact Borel schedules, finite signed moment prices, finite
  nonnegative schedule prices, physical infimum, and pointwise marginal
  minorants occur in the printed order. The proof includes the bounded
  two-marginal Kellerer dual, rather than assuming it. Infeasibility is
  (+infty) and finite attainment is characterized without claiming every
  problem attains.
- **Theorem 13.3.1, pp. 237–238, smooth direction:**
  `SmoothAgreement.lean` proves attainment under feasible bounded
  continuous moments and exact ordinary moment pricing in the original
  Borel spaces, after a common topology refinement with the same Borel
  sets. `ContinuousPotentials.lean` proves the bounded continuous
  marginal-potential formula at every inner price on the **refined**
  marginal spaces, not on the old topology.
- **Two separate converses for Theorem 13.3.1:**
  `E0CompactConverse.lean` exhibits identical atomless marginals and
  a compact allowed set with supported graph plans of score (1-2^{-n})
  and no (randomized or deterministic) feasible plan of score one.
  This gives (4) → (1), with the printed (2) → (3) → (4)
  specializations also checked. `E0OrdinaryConverse.lean` gives
  (5) → (1) with a different witness: attained physical optimum zero,
  ordinary finite price one, one bounded nonnegative one-Lipschitz zero
  moment. Both use the topological HKL embedding; the ordinary gap
  is not used to infer nonattainment. The measurable-tests criterion of Theorem 13.3.2 is checked in the
  [separate transport-endpoints group](../transport-endpoints/).

The book source is at
[`shalunov/math@1621996e`](https://github.com/shalunov/math/tree/1621996e10de8a2503cd8b990e4a54b1fd83e6bc);
the source anchors are `geo:const-smooth` in
`Source/Geometry-of-Measure-Extensions.tex` and
`Source/jaffe-scheduled-dual.tex` for the scheduled pricing theorem.
`THIRD-PARTY.md` records the unchanged Atlas finite-flow module and
the backported Tau Ceti modules, with their exact notices retained.

## Standalone clean replay

Supply the stock Lean **4.35.0** executable
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and a Mathlib checkout
at `56a005855ea17e0b0958f73ec801ae140b0a1679` with that checkout's
normal pinned dependencies and compiled Mathlib objects available.
The replay itself does not fetch anything or modify that checkout.

```bash
LEAN435=/path/to/lean MATHLIB435=/path/to/mathlib bash verify.sh
```

Run `verify.sh core` for Theorem 13.4.1 and the positive and continuous
parts of 13.3.1 without compiling HKL. The default `all` also checks both
converses. The build starts with fresh lane artifacts, enables strict
implicit-variable checking and warnings-as-errors, then prints the
axioms of the listed endpoints. It needs Bash, Git and Python 3.
It admits only the standard `propext`, `Classical.choice`, and
`Quot.sound` dependencies. The checked source closure contains no
Challenge/stub dependency. Separate module lists show the exact
build order and `SHA256SUMS` covers the release files.
