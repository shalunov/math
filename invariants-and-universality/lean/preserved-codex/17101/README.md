# Theorem 17.10.1 · Metric hosts for compact and locally compact groups

[Invariants and Universality, printed page 378, label `new:host:doucha`](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-main-hosts.tex#L1-L17)

The formal endpoint in `Endpoint.lean` is unconditional.

```lean
theorem printed_17_10_1 : Printed17101 :=
  ⟨common_iff_uniform, compact_joint, locally_compact_joint⟩
```

Here `IU17101.Printed17101` unfolds to

```lean
(∀ C : Set MG, C ⊆ Comp → (CommonHost C ↔ UniformTB C)) ∧
  Joint Comp dominatingNumber ∧ Joint Set.univ 𝔠
```

The theorem numbered 17.10.1 has three clauses. The book gives the proof across
subsections 17.10.1–17.10.3. This project proves the three assertions. It
uses alternative arguments for several steps, and makes no claim about all
stronger auxiliary observations in the text.

## Category and quantifiers

`HostCategory.lean` uses `MG` for groups on small carriers (`Type`) equipped with
their given metric and the original `InvariantsUniversality.LCLower.Eligible`
proof. The topology is induced by that metric. Groups are separable and locally
compact, with a topological group structure and a metric invariant under both
translations, bounded by 1. Compactness defines the subclass `Comp`. For
compact metric groups, separability and local compactness follow automatically,
as checked in `audit/Category.lean`.

`Receives H G` means `∃ f : G →* H, Isometry f`. Thus the maps go from **guest
to host** and are injective and continuous. These are the same arrows for
all three clauses. Uniform total boundedness requires a common bound at every
positive radius, using finitely many centres in each guest. Classes are
arbitrary sets of bundled groups. The common compact host need not be a member
of a given subclass.

`Joint C κ` requires an indexed family of hosts in C of cardinality exactly κ
receiving all members of C, and proves κ is at most the size of every such
family. The index types, like the carriers, are in `Type`. Here 𝔡 is the
infimum of the sizes of eventually dominating families of functions ℕ → ℕ,
with attainment proved. The continuum is Mathlib's 𝔠. The expanded example
in `audit/Check.lean` checks the arrows, finite nets, attainment and minimality
directly from the endpoint.

## Proof guide

1. **One compact host implies uniform nets.** Pull half-radius nets back to
   guest points for every occupied ball (`Nets`).
2. **Small compact linear quotients.** Left translation on real L² moves the
   distance function. Average a rank-one operator over normalized Haar
   measure and extract a nonzero eigenspace detecting that translation.
   Finite products of these representations yield small kernels. Quotient
   by the kernel with a compatible metric and controlled loss
   (`HilbertAction`, `HaarAverage`, `Spectral`, `PeterWeyl`, `LinearQuotient`,
   `CompactQuotient`).
3. **Correct multiplication.** Averaging the multiplicative difference
   quotients of a Borel map bounds the new defect by 2D² in the representation
   algebra. Approximate points of a small closed convex hull by group values
   using fractional displacements and products. A measurable selection halves
   the defect. Iterating gives an exact homomorphism with uniform error
   control (`Fractional`, `Projection`, `Defect`, `Retract`, `Iterate`, `Stability`).
4. **Remove additive expansion.** Regularize the quotient metric by
   infimal convolution. A finite net of normalized displacements and
   quadratic power estimates produce a uniform power test. Rescale the
   target metric once, before choosing a nearby guest. This gives exact
   contractions with prescribed additive loss (`LinearEstimate`, `Regularize`,
   `PowerBound`, `PowerTest`, `Correction`, `IU17101.local_contractions`).
5. **Obtain a finite menu and a single host.** Use a small set of realized
   codes and compact completions of metric ultraproducts. Uniform nets
   transfer to the limit. Finite distance and multiplication tables produce
   Borel maps on a set of indices in the ultrafilter. The preceding local
   contraction statement and the ultrafilter argument give finite menus at
   every tolerance (`UltraGroup`, `UltraCompletion`, `UltraMap`, `CompactLimit`).
   Combine each menu by a finite product and use the infimum of prefix
   maxima plus dyadic errors for the full product metric. The diagonal
   homomorphisms are exactly isometric (`MenuProduct`, `ProductMetric`).
6. **Compact joint number.** Binary block groups with their first-difference
   metric provide 2^f(n) points at scale 2^(-n). Packing bounds on each host
   yield a dominating profile. In the other direction, enlarging an
   eventually dominating family by one natural parameter gives pointwise
   dominating net profiles. Apply the common-host theorem to each profile
   (`CompactLower`, `Nets`, `Joint`).
7. **Separable locally compact joint number.** The original three-generator
   wreath guests of `lower/LocallyCompactLower.lean` give the continuum
   lower bound through the countable quotient detector. For the upper
   bound, completeness follows from left invariance and local compactness.
   Rational cuts of distances from products of two dense-sequence elements
   to a third encode the group and its metric. Equal codes give an isometric
   homomorphism by extension from a dense set. Select one group per realized
   code (`LCUpper`, `Joint`).

The compact lower bound uses binary groups instead of the text's tori.
The locally compact lower bound concerns isometric embeddings and uses the
previously checked wreath construction. The stronger auxiliary obstruction
for abstract embeddings of simple groups is outside the three stated clauses.

## Original verification

[Source selector](source-selectors.tsv) pins the exact 33 proof modules, including the previously published [GroupUniversality](../../group/GroupUniversality.lean) and [locally compact lower bound](../../verified/components/LocallyCompactLower.lean). Their original object hashes matched on recompilation. Select this package as an isolated module root: names such as `Joint` and `Endpoint` are local to the proof. [Direct imports](checked/logs/imports.json) give the nominal dependencies. The two existing book sources remain at their original paths.

Stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` checked all 33 original modules with warnings fatal and separate named stock kernel replay. The original [check report](checked/logs/strict.log), [module identities](checked/logs/modules.tsv), [endpoint module build](checked/logs/compile-Endpoint-public.log), [kernel endpoint batch](checked/logs/replay-11-public.log), and [axiom audit](checked/logs/audit-all-public.log) preserve the result. The 144 original axiom checks report only the standard Lean trio. Files marked `-public` redact local path strings; no proof source or mathematical output was changed.
