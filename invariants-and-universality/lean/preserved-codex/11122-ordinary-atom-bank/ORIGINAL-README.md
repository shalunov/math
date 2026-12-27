# IU §11.12.2, ordinary measure-theoretic part only

The reference is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex,
lines 1372–1386, geo:l:random, blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

The only new module is IU11122AtomBank, in namespace
InvariantsUniversality.RandomAtomBank. Its only dependencies are stock Lean
4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 with the
published lake-manifest. mathlib.tsv lists the manifest and direct imports in
order. No private provider is needed.

* Lines 22–65 normalize an equivalent probability, extract the countable set
  of positive singleton masses, restrict off those atoms, and pull an
  outer-null exceptional set back to a measurable null patch.
* Lines 67–132 give the supplied typed agreement and its derivation by coding
  the joint target in a real. The family of patches is chosen simultaneously.
  The resulting core has exactly the outer mass of the original set.
* Lines 134–206 implement jointly Borel lookup with default, countable-bank
  evaluation and compatibility for every array and every core point. The
  evaluator input is an actual jointly measurable function from a real code
  and a sequence of bit strings to a real.
* Lines 207–255 implement Lusin by a large compact subset of the graph
  under a finite equivalent probability. Projection is a closed embedding
  and Tietze extends the second coordinate. The intersection of the projected
  compact set with the arbitrary core has positive Lebesgue outer measure.
* Lines 256–298 establish the measurable-section argument by Fubini, for
  arbitrary s-finite parameter laws restricted to a positive condition.
  The measurable set of points with conull sections contains the whole
  nonmeasurable ground core. The section lower bound excludes null covers.
* Lines 300–342 bundle these results in Bank.Conclusion,
  late_of_agreement and late_of_ground.

There is no forcing extension here. The readout is the value of the
supplied evaluator on the indexed strings. No assertion identifies it with
an arbitrary interpreted function name. The translation of an alleged
extension null cover to the measurable section hypotheses in the same
model is also missing. The public 11121-forcing-calculations scope at
1c0e64a049f92c85189bf3eb685820ef40514e41 does not discharge these steps.
No whole-lemma or publication claim is made.

## Replay

Start from stock Lean with the pinned Mathlib package and its dependencies
on LEAN_PATH. In this directory run bash check.sh. The original invocations,
exit status, named kernel replay and declaration audits are in logs. The
audit and expanded type inputs are included verbatim. A replay writes only
the local obj directory and standard output.
