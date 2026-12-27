# Variable tree histories and quotient actions

This is a checked component for Appendix A.2.1. The main declaration is
ToralAbC.Nested.Variable.variable_hierarchy in src/VHierarchy.lean.
It includes a failure of a metric requirement for this particular encoder.
There is no numbered theorem claim.

## Construction

The domain is the original ToralAbC.Trees with levels of every finite depth.
VHistory uses the positive enumeration in the retained History module.
VBook makes a Book per tree. The full ordered positive prefix determines
the group budget and the active maximum depth sets the roster width.
The slot rule uses active indices and spare bits. In each selected book
the finite Words data ignore the extra bit-word argument. Dependence on
the tree enters through the book itself and the actual path uses its own
bits. No common ratio across different histories is needed here.

height_eq and realized show what every actual phase uses. VContinuity
proves local constancy of each finite phase along the original tree domain
and uses uniform smooth tails to prove smooth_realization for the selected
family, with two smooth inverse lifts, both area laws and all derivative
tail bounds. VRows relates the rows to the exact permutation reads.
native_pairs counts cyclically adjacent stripe pairs, including wrap.
VCounts gives the true balanced multiplicity with the inherited q term.
The extra prime restriction in the auxiliary odometer statement E2 is
not claimed.

For every active level, VLevels and VBirth give the actual central
criterion at birth, propagation by the product relation, and the
2^(4 E(n)) adjacent fiber count. VNames and VExpand check injectivity,
decoration length, finite row correspondence and literal odometer
reblocking at any earlier stage. VInherited proves freeness, the
predecessor rule and the sign-dependent coordinate action on old
quotient words. VOrbits identifies collapse for an even displacement
by vanishing of its projected group vector. VCrops bounds the loss
from deleting just the newest markers at arbitrary offsets.
VThreads characterizes branches by eventually compatible odd quotient
actions with physical column reversal. This equivalence concerns
permutations of finite classes. It makes no dynamical isomorphism claim.

## Obstruction

At stage n+1 one can change a spare bit indexed by a member of Fin (n+1).
At any one column at most one of the n+1 probes changes the selected old
word. The same sparsity survives the full twist with all historical letters.
Averaging and an increasing match on unchanged positions give a pair of
whole decorated words with fbar at most 1/(n+1). The probes differ in
the first quotient and even lie outside the full orbit of the origin.
See small_outside_orbit and no_uniform_separation. Thus the conclusion
of Kunde Proposition 63 for level 1 cannot be satisfied by this encoder.
A replacement for the sparse readout and the ordered substitution is
required before the recursive estimates (5.19) and (5.20) can apply.
This finding concerns the construction here only.

Open work includes the genuine separation-producing substitution and
unique readability, shift-law identification, weak mixing, both measure
conjugacy implications and the Lebesgue square-root reduction and
analytic-completeness statement.

## Inputs and checks

The book reference is iu-viii-appendix.tex lines 245–301, Git blob
9723d891f3365099084ad9d24dfa64a6b5ee5531 at shalunov/math
6fcbf322f7427c66d562949b1380a8b2cf5c36c9. The primary reference is
P. Kunde, DOI 10.1007/s00208-024-02890-0, arXiv 2303.12900v2,
Theorem 3, sections 5.1 through 5.3 and Proposition 63.

The exact Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
inputs appear in pins.tsv. The 85 retained project sources and omitted
objects are mapped in carried-providers.tsv. The complete import order
and identity tables are modules-order, providers.tsv and provider-objects.tsv.
The project rows in pins.tsv use original source manifest hashes.
The checks directory contains the invocation scripts, input drivers and
checks/order. The scripts refer to the original sibling roots in env.sh.
No compiled objects or donor sources are included in the portable files.

There are 28 source files, 1999 lines and 80256 bytes. Each new module
has a trust-zero warnings-fatal compiler receipt and a separate leanchecker
receipt. Independent replay imported only Init, SWScheduled, IUDecoration
and FSTwist as roots. It replayed 415 fresh declarations and compared
every one of 153 theorem types and proof expressions. The original
axioms.log, types.log and named-kernel.log are in receipts. No donor
proof was recompiled or replayed. SHA256SUMS covers all portable files
except itself. The other hash files also identify the retained objects
and frozen inputs in their original locations.
