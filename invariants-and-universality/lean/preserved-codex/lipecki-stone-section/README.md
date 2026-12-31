# The extension question after Lipecki (2013), Proposition 4.6

The answer is negative. Import `Lipecki.Events`. The pinned statement is in [Geometry of Measure Extensions, lines 1262–1263](https://github.com/shalunov/math/blob/cc47a8e7ab68f356b21c8cac6a9b13d6f0162107/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1262-L1263). The text at that pin already contains the mathematical answer. This is an independent Lean proof of that answer.

## What the entry points say

* `Lipecki.literal_answer` excludes weak-star continuous linear extensions of all positive charges even if they need agree only on the original finite–cofinite events. `Lipecki.after_prop_4_6` covers the printed extreme-preserving requirement.
* `Lipecki.section_criterion` proves the equivalence with the existence of a continuous right inverse in the Stone setting. The forward direction needs only a continuous choice of extreme lifts on Dirac laws. The reverse direction pushes charges along the section. `Lipecki.base_event` gives zero approximation error via the preimage of every clopen.
* `Lipecki.no_simultaneous` uses continuity at the limiting point mass alone. No linearity or extremality is imposed. `Lipecki.no_even_limit` spells out the obstruction on the actual even event.
* `Lipecki.Signed.signed_extension` shows why positivity matters. A continuous linear extension on signed charges exists. `Signed.correction` gives the two endpoint corrections and `Signed.fails_positive` tests its failure of positivity on the mass at zero.

## The counterexample

The base X is the compact real subspace with points 1/(n+1) for natural n and the limit 0. The compact closed subspace S of X times Bool has a single point of the right parity over every isolated point and both Boolean values over 0. The standard compactness and zero-dimensionality instances for both spaces are checked by Client.lean. The projection p is bundled continuous. Theorems proj_surj, unique_fiber, atom_subseq and no_section prove that p is onto and has no continuous section.

The order isomorphisms stone_X and stone_S identify all clopens by their traces on the isolated points. Theorem large_iff gives eventual constancy separately on each parity subsequence. The two algebras are defined by finite or cofinite membership and Mathlib's generateSetAlgebra applied to the same family with the even event adjoined. Theorem inclusion_stone identifies pullback with the actual inclusion.

Charges are Mathlib WeakDual objects on real continuous functions, with their weak-star topology. Theorems small_additive, large_additive and event_nonneg verify the induced event values. Theorem agrees_iff identifies equality of the actual base-event values with clopen agreement. The proof of point_lift_iff uses positivity and a uniform bound on a continuous function off a single isolated fibre. Thus each lifted finite Dirac law is forced and the continuous even-event evaluation alternates between 1 and 0. The original Dirac laws converge weak-star to the mass at infinity by dirac_limit.

The general criterion uses equality of all continuous test integrals for the marginal. ExtremeLift unfolds the usual strict convex decomposition condition within that fibre. For the counterexample the weaker agreement only on clopens is sufficient. No representation theorem for arbitrary set functions is assumed.

## Checking privately

The project uses Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. There are no monograph imports. Set LEAN_BIN to the directory of the existing Lean binaries and MLROOT to the Mathlib checkout with its compiled objects and package objects. The defaults are the retained local paths.

    sha256sum -c SHA256SUMS
    mkdir -p build/Lipecki
    ./lean-local Smoke.lean
    ./lean-local Stone Topology Algebras Traces Dual Obstruction
    ./lean-local Section Restriction Support Criterion Signed Events
    ./lean-local Client.lean
    ./lean-local checker

The receipts directory records the public source pin, initial imports and environment, 38 axiom checks, the object hashes and the scoped Lean kernel replay of all twelve new modules on retained imports. No old modules were rebuilt. The archive contains source and text receipts only.
