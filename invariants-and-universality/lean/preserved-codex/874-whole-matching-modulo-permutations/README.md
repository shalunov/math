# Theorem 8.7.4 · Matching modulo permutations

The Lean declaration `IU874Finite.printed_matching_8_7_4` is in
`src/IU874Printed.lean` lines 15–45. The source is a finite specialization
of `Joined224.printed_matching_2_2_4` in the very same model.

## Book and provider

- [InvariantChoice.tex](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1098-L1122)
  has conventions at 41–63, 810–816 and 1099–1103. The statement tagged
  `inv:t:perm` is at 1105–1117 and its proof at 1119–1122.
  The Git blob is `2cc034353cd9a50c6549fd7924becdadce71f143`.
- [Least-Supports.tex](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L351-L466)
  defines the compact setting and product order at 351–361 and states
  `ls:thm:rmatching` at 363–379. Its proof is at 381–466.
  The Git blob is `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`.
- [IU224Printed.lean](https://github.com/shalunov/math/blob/737a889bc00ce01fa7c3beb824b3d9f27fc58657/invariants-and-universality/lean/preserved-codex/224-whole-compact-target-matching/IU224Printed.lean#L38-L72)
  supplies the proved compact theorem. Its Git blob is
  `b3f397b9889b566297e8031203b496d9604264e5`. The package uses this
  public proof directly. All 618 public modules, with source and object
  identities, are listed in `pins/providers.tsv`. No private providers are required.

## Finite specialization

1. `IU874FiniteCover` chooses one cover index per enumerated element by
   induction over the model's naturals. The finite image of the sequence
   covers the group, including a possible empty enumeration. Separation
   inside the model and `IU222FO.fin_sub` give finite fibers for any map
   defined on a subset of the finite input list.
2. `IU874FiniteAction` enumerates the power set of a finite set by taking
   images of subsets of the enumeration length. For a finite position
   set J, the graphs of permutations of J belong to P(P(P(J))) by the
   ordered-pair definition. Thus the group is finite. This works on
   both position sets and uses no external bound on their lengths.
3. `IU874Compact` applies finite subcover selection to the internal
   relatively open covers in `Joined224.CompactOn`.
4. `IU874Printed` uses `IU222FO.finite_countable` twice and supplies
   the proved compactness. The forward implication keeps the same
   witnesses and projects surjectivity from the nonempty finite fibers.
   The reverse implication constructs those finite fibers from the
   supplied surjection, then applies the reverse compact implication.

## Interpretation

`IU823FO.Model` has the ZF schemes for coded membership formulas.
`IU823FO.AD` quantifies over internal games and internal strategies.
The indices in `FiniteIn` are internal naturals, with no standardness or
transitivity restriction. Parameters are real arrays `IU222FO.Rows`.
`IU224.Action` requires genuine permutation graphs, identity, inverses
and closure. `IU224.Preserves` preserves degrees.

The carrier `IU224.orbits` consists of orbits of degree tuples.
`Joined224.law` takes all internal subsets whose sampled preimage is
typical for the independent fair rows. See `IU222Cost`, `Samples224`,
`Law224`, `Actions224` and `OrbitJoin224`. The audited specialization
of `Joined224.orbit_ultrafilter` gives the ultrafilter property.
The left hand side quantifies over an actual internal map on the product
of T with the source orbits. The pushforward equals the target orbit law.
In `IU224.tensor`, V tests the set of t with a large inner slice.

The right hand side uses G-invariant U and a surjection from U to K.
For every i in U the input parameter is Turing reducible to the output
parameter at δ(i). For each g, some h fixes J ∖ K pointwise and agrees
with δg after applying h to δ. The residual quotient uses restrictions
to J ∖ K of elements fixing K pointwise. Its law is the image of V
under a map on T. No nonemptiness of I, J, U or K is required.

## Checking the source

Use the stock Lean release identified in `pins/platform.json`. Each
row of `pins/providers.tsv` identifies the file at its revision in
`shalunov/math`. The table is in dependency order. The first 617 rows
come from the three public ledger parts concatenated as `pins/imports.tsv`.
The final row uses the production entry in `pins/iu224.tsv`.
`pins/ledgers.tsv` records those four public files. The Mathlib manifest
is pinned for the environment. Only stock Lean and the public modules
in the table are imported.

Place the verified provider objects on LEAN_PATH, with a fresh output
directory first. For source-only builds, provision any missing providers
from the pinned source files with the corresponding module basenames
and `lean --trust=0 -j1 -o ../obj/M.olean M.lean` in dependency order.
Compare object hashes to the table. From `src`, compile each production
file in `source-order.tsv` order and check each object by its module name.

```sh
lean --trust=0 -DwarningAsError=true -j1 -o ../obj/M.olean M.lean
LEAN_NUM_THREADS=1 leanchecker -v M
```

From `receipts`, check `FinalAudit.lean` with the same strict Lean flags.
The log records declaration origins, direct references, the expanded
statement, and transitive axioms. The audit also checks all internal
initial segments, the empty set and the orbit ultrafilter specialization.
Empty compiler logs mean no diagnostics. Kernel logs name the checked
modules. Hashes of the build objects are included for comparison.
`SHA256SUMS` covers every other file in this source package.
