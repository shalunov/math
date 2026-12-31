# The augmenting-path alternative for indicator costs

Lean source and receipts for the structural result at
[inv:augmenting](https://github.com/shalunov/math/blob/bd34bf5169bae8872f9db529475fae9f030959d6/invariants-and-universality/Source/InvariantChoice.tex#L3180-L3223),
answering the cyclic monotonicity question of Jaffe–Raban §1.3 in the stated setting.

```lean
import JR.Theorem

#check JR.augmenting
#check JR.augmenting_preorder
#check JR.standard_augmenting
#check JR.standard_preorder
#print axioms JR.standard_preorder
```

## Scope

The cost is zero on R and one outside R. For analytic R, M, M ∩ R and
M ∖ R, each theorem gives all three pairwise equivalences between cyclic
monotonicity on M, absence of a finite directed path from a bad first
coordinate to a bad second coordinate, and a Borel indicator certificate.
The inequality holds everywhere and is tight on every element of M.
The preorder specialization requires reflexivity and transitivity of R
and gives the same Borel set in both coordinates.

The main theorems use arbitrary compatible Polish topologies with Borel
sigma algebras. The standard Borel versions choose such topologies using
Mathlib's upgradeStandardBorel. The two theorems ending in _borel derive
analyticity of the pieces when R is Borel. The analytic M argument is
kept in the printed signature even though analyticity of both pieces
already suffices. No coupling optimality or Monge assertion is made.

## Proof map

* JR/Core.lean defines the graph, the cost, arbitrary tuples indexed by
  Fin n, and the potentials. It proves the sum comparison by reindexing
  along an arbitrary permutation.
* JR/Paths.lean reduces genuine reflexive transitive closure paths to
  alternating paths in both settings. In the preorder case consecutive
  forward edges compose and diagonal arrows handle consecutive reverse
  edges and length zero.
* JR/Rotate.lean uses Fin.snoc and Fin.cons and the explicit permutation
  finRotate. Two occurrences of bad pairs cost two even when identical.
  The rotated cost equals the cost of the single remaining corner.
* JR/Reach.lean presents finite reachability as a countable union. Each
  additional vertex is witnessed by a continuous projection of an
  analytic intersection.
* JR/Separator.lean applies the existing analytic_preorder_borel_upset_separator
  to the two continuous images of the bad set. It restricts this Borel
  upset to the two coordinates, obtaining the pointwise inequalities.
* JR/Theorem.lean specializes to disjoint inclusions or two identity
  maps and supplies all six statements.

## Audit

Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The three public donor files match the archived Git blobs in
evidence/Public.txt. Only AnalyticHull, AnalyticQuotaStandard and
IUObservableAnalyticOrderStock were required beyond the stock imports.
No donor proof was changed. The last file provides the exact separator.
The new application comprises six files checked with warnings as errors.
Client.lean prints the definitions and checks the 28 public theorem
signatures and axiom sets. Kernel.lean replays just the application in a
fresh kernel over the donor and stock imports. It verifies 57 declarations,
including 33 theorems, and compares the types of the replayed entries.
The two audit files are independent of the proof imports.

Run bash check.sh with LEAN_ROOT and MATHLIB pointing to the pinned Lean
directory and precompiled Mathlib source tree. It checks input digests,
compiles only absent project objects, compares object digests, then
compares the client and kernel receipts. No cache or network access is
used. The source archive excludes compiled objects.
