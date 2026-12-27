# §8.8.1 · Tested event integrals for the original observation

The main result is `IU881.Freeze.observation_event_integral` in
`src/IU881EventIntegral.lean`. The direct form for an existing
`HistoryData M` is `IU881.Freeze.observation_tested_event`.
The mathematical context is the one-output prerequisite in
`InvariantChoice.tex`, lines 3490–3524 at shalunov/math revision
`6fcbf322f7427c66d562949b1380a8b2cf5c36c9`.

## Result

In an arbitrary IU823FO.Model, assume internal AD and the original
obstructs p G B. Take the unique NativeFair graph μ, the least-live
observation F, its original pushforward observedMass and the original
kernelGraph. For every model Borel name event E and every model Borel
raw event A the theorem proves

    ∫_E K_y(A) d(observedMass)(y) = μ(A ∩ F⁻¹(E)).

It also proves, for each internal history code a,

    ∫_E K_y([a] ∩ A) d(observedMass)(y) = μ([a] ∩ A ∩ F⁻¹(E)).

Here [a] is inputCell M a. The integral is the original railIntegral
using the coded lower dyadic layers of the displayed evaluation. The
proof gives convergence of the layer sums to the raw mass, finite cut
laws on both sides and equality of the two actual graphs on ActualBorel.
All depths, countable rosters and NumberCuts are those of M.

The result leaves the original obstruction in force. The ratio for
conditioning jointly on a history and a name, the second observation,
Bayes and energy estimates, and the full numbered result remain outside
this scope.

## Proof route

1. IU881RailBounds and IU881RailFinite compare finite layer sums with
   constant bounds, prove joint definability in the integrand and the
   integration set, and use rail_increasing to pass finite additivity
   in the test set to the supremum.
2. IU881RailMesh and IU881RailAdd prove a mesh times mass error bound
   and exact additivity for sums in the unit interval. Intersect the
   two partitions at half mesh. On each intersection the two lower
   endpoints sum to a common lower bound for the two integrals under
   comparison, after scaling by mass. Their upper endpoints give a
   common upper bound one mesh higher. Internal finite sums preserve
   the total error bound. Then mesh_close removes the error.
3. IU881RailPull identifies every pulled layer and its actual mass via
   observed_read. Intersection with a common conull set preserves each
   layer mass. The initial bin and each strict threshold for historyQ
   match the former raw lowerIntegral bins.
4. IU881RisingRails, IU881RiseTail and IU881RiseIntegral construct the
   internal table of increasing cuts and the roster of sets where the
   supremum is at most the current value plus a mesh. Coverage follows
   from cut supremum and nonabsorption of a positive cut. Intersect with
   E and pull back through F to apply tail_small to the original μ.
   The half-mesh estimate on the good part and half-mesh bound on bad
   mass give convergence of the observed integrals.
5. IU881KernelPrefix identifies eventPartial with the kernel evaluated
   on PrefixUnion for each disjoint roster. Kernel countable additivity
   yields the pointwise union of cuts. IU881TestedLaw uses the preceding
   convergence and exact finite partial sums to prove FiniteCutLaw for
   testedLaw before invoking uniqueness. The other graph is restricted
   to obsPull E by restricted_law.
6. IU881TestedCylinders applies conull agreement on kernelNames, the
   history bin match and borelReadback. The depth-zero cylinder identifies
   the totals. finite_eq_of_cylinders gives graph equality, including
   when E has zero mass. IU881EventIntegral identifies the two upstream
   fair graphs by native_fair_unique and packages the tested identities.

## Frozen dependencies and records

The sole direct upstream import is IU881EventKernel, Git blob
`290f9cae93b8667eca402075693efb109d42d5bd`, in
`invariants-and-universality/lean/preserved-codex/881-observation-event-kernel/`
at shalunov/math `b2f10801e8501e10b3ceee9792b30002679d6f7e`.
Its source-order ledger has Git blob
`e20fe0f42d3d28b7c13eb249005372715901252b`.

Providers.tsv records the 413 frozen proof modules in import order.
Each entry includes repository revision and path, Git blob, source and
object SHA-256 and direct imports. Platform.tsv records 925 modules for
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its packages.
The checks compare the pinned sources and compiled objects before and
after the new verification. Frozen code and compiled objects are omitted
from the source delta.

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` checks the
12 proof modules and one audit module with trust zero, warnings as errors
and auto-implicit parameters disabled. The run records a separate stock
leanchecker replay for each new module. The audit covers 76 theorems
and 13 definitions or structures. Both endpoints use only propext,
Classical.choice and Quot.sound.

The original strict and kernel logs in run/receipts bind the input
manifest, the preceding source-order ledger prefix, the source bytes
and the compiled object. IU881EventIntegralAudit.strict includes the
expanded definitions and named type and axiom checks. named-axioms.txt
indexes the latter. From the extracted root, the following commands
verify the archived files and receipt chains without running Lean.

    sha256sum -c SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

check.sh records the checking procedure for a fresh directory without a
run tree. It requires the pinned toolchain and the existing pinned objects.
IU881_SOURCES is a JSON mapping from provider groups to flat source
directories, IU881_MATH is the Mathlib root, and IU881_IMPORTS gives
the colon-separated absolute search path for the frozen objects.
