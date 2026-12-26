# Invariants and Universality · Theorem 15.10.1

The cubic test is proved for every field and every finite-dimensional Lie algebra of class at most three, including smaller classes. The conclusion covers the unrestricted embedding equivalence and existence of a finite-dimensional extension.

## Entry point

```lean
import IUPrintedCubicTest15101
#check IUCubic.printed_cubic_test_15101
#print axioms IUCubic.printed_cubic_test_15101
```

The theorem takes a field `K`, a Lie algebra `L`, a finite-dimensional instance and `h : ClassLEThree L`. It constructs `D := canonicalSplit K L h` on the three actual lower central layers. Write `test` for

```lean
∀ χ : Module.Dual K (third K L), tensorT D.β D.τ χ ∈ tensorJ D.β
```

The result is `(EmbedsOverGraph K L ↔ test) ∧ (test → EmbedsOverGraphFinite K L)`. Both existence predicates quantify over ordinary injective Lie homomorphisms. The extension has a surjective Lie homomorphism to a graph Lie algebra with central kernel. Only the second predicate imposes finite dimension on the entire extension. The proof supplies the splitting, bracket laws, coordinate data and witnesses internally.

## Checked scope

| Printed text | Where to look |
| --- | --- |
| Lines 1813–1825, graph convention and arbitrary characteristic | `IUCubicGraph.lean` and `IUCubicQuotient.lean`. One orientation per unordered pair, no loops, and a basis indexed by the disjoint union of vertices and edges. `GraphBasis.ofBrackets` derives the formulas from the bracket relations. `bracket`, `missing`, `central` and `twoStep` recover them. `overGraph_iff` proves equivalence with the coordinate description via the quotient by the central kernel. |
| Lines 1841–1849, the layers and tensor | `IUCubicLayers.lean` proves `classLEThree_iff` with Mathlib’s lower central series at index 3. Its indices 1 and 2 give the derived and third spaces. The first two layers are quotient spaces. `canonical_β`, `canonical_τ` and `canonical_T` identify the induced maps on arbitrary representatives. |
| Lines 1850–1862, the three generator families | `IUCubicCore.lean` uses the alternating determinant a(x)b(y) − a(y)b(x) and represents β⁎(W⁎) by its actual image in scalar forms. `IUCubicTensor.lean` forms the algebraic tensor product U ⊗ V⁎. The span `tensorJ` uses exactly `TensorGen.left`, `right` and `diff`. Each required oriented wedge has a membership proof. `tensorEval_injective` and `tensorT_mem_iff` justify the evaluation model. No equality with the full alternation kernel is assumed. |
| Lines 1864–1868, both conclusions | `IUPrintedCubicTest15101.lean`, especially `test_of_embedding`, `finite_of_test` and `printed_cubic_test_15101`. The sole hypotheses on L are the ones above. |
| Lines 1870–1882, arbitrary host | `IUCubicNecessity.lean` extends χ by a linear left inverse on the embedded third layer and uses the union of the supports of a finite basis. Triple brackets depend only on the generator coordinates. The projection kills the third layer and each nonzero triple coefficient comes from a genuine edge. `IUCubicCyclic.lean` groups triples by insertion into a finite set and uses Jacobi differences between available terms. This avoids division by 2 or 3. |
| Lines 1884–1903, finite graph gadgets | `IUCubicGadgets.lean` realizes repeated endpoints on two vertices and cyclic differences on three. Vertex labels may coincide. Each gadget satisfies Jacobi for arbitrary vertex vectors. The central pushout is written directly in coordinates, by multiplying each top-line coefficient by its vector in Z and adding the contributions from disjoint summands. A basis of Z reconstructs the vector-valued tensor. Spanning of W extends the identity to all mixed brackets. |
| Lines 1905–1916, correction and injectivity | `IUCubicHost.lean` constructs a Lie algebra with coordinates for graph vertices, graph edges, V, W and one shared Z. Its extra bracket on V records (β,F). The graph projection keeps the graph coordinates and a basis of V as isolated vertices, with kernel the extra W and Z. The embedding retains the full split coordinates, so it is injective. Neither a graded input splitting nor F = 0 is assumed. |

For downstream use, `IUCubicApplications15101.lean` provides `any_host_test` with independent universes for host and quotient, `tensor_on_representatives`, and `finite_graph_of_embedding`. The last theorem additionally verifies finite dimension of the quotient and finiteness of both index types. The first reusable combinatorial result is `IUCubic.cyclic_mem` in `IUCubicCyclic.lean`.

This package concerns only Theorem 15.10.1. The next obstruction example and Theorems 15.10.2 and 15.10.3 are outside its scope.

## Source and verification

- [Manuscript source](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L1813-L1916) at `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`. The theorem begins on line 1864, printed page 311 (PDF page 326). The proof ends on printed page 312.
- [Public Lean baseline](https://github.com/shalunov/math/tree/c8d7e682408dd48e43a24a49ef3981f61e7d7392/invariants-and-universality/lean) at `c8d7e682408dd48e43a24a49ef3981f61e7d7392`. The Lake files and toolchain file are byte-identical to that revision. The twelve Lean source files in this directory are original to this proof package. All their imports are literal local module names or pinned Mathlib modules.
- Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The lockfile fixes all inherited packages.
- `upstream.tsv` records each upstream commit, path, Git blob and SHA-256. `imports.tsv` records each importing module, literal import and SHA-256 of that dependency’s source. `local-objects.sha256` lists the exact compiled object hashes. The project’s twelve original Lean files are preserved here in their original [build order](build-order.txt); the upstream dependencies are not duplicated.

## Original verification

[Strict replay](replay-public.log) records twelve strict trust-zero compilations, twelve named stock Lean kernel replays, and a 26-declaration audit using only the three standard Lean axioms. [Fresh replay](fresh.log) records the endpoint check from an empty environment. Only the producer's local build directory was redacted from the first log; original SHA-256 `31d35c9c098a3a2b4fc164123dbb9b931272cf5d907637fa251b02a725ded1b4`.
