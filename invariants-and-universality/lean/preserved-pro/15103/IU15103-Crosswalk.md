# Theorem 15.10.3 · Exact width at every infinite cardinal

[The pinned TeX](https://github.com/shalunov/math/blob/483c397a3980d88e29114cdb56cee6af987e126e/invariants-and-universality/Source/Boundary-of-Universality.tex#L2027-L2036) states the theorem on lines 2027–2036. The definition on lines 1975–1983 fixes the unit of width as the number of generators in a block. The [published PDF](https://github.com/shalunov/math/blob/483c397a3980d88e29114cdb56cee6af987e126e/invariants-and-universality/Invariants-and-Universality.pdf) prints the theorem on page 314. Subsection 15.10.3 begins on page 313 and also contains the separately numbered Theorem 15.10.2 on universality and Borel hosts. This verification covers the numbered Theorem 15.10.3.

The joined statement is `Width.exact_width_at_every_infinite_cardinal` in `src/IU15103.lean`, lines 57–62. Its three projections are checked against explicit types in `src/IU15103Printed.lean`. The line numbers in the following table refer to that file. Each type uses Lean and Mathlib terms directly.

| Printed requirement | Expanded Lean statement | Where the proof is discharged |
|---|---|---|
| Every infinite ρ, including singular ρ | Lines 13, 57 and 97 require only `ℵ₀ ≤ ρ` of the cardinal. `ρ.ord.ToType` has cardinal ρ. | `algebra_width`, `group_width`, `Cardinal.mk_ord_toType` and `small_blocks` |
| Lie algebra over every field k, dimension ρ | Lines 13–17 quantify over `[Field k]` and specify a bilinear, alternating product satisfying cyclic Jacobi. | `paths_rank`, `Paths.alternating`, `Paths.jacobi`, `lie_iff_mathlib` |
| Associative nilpotent algebra over every field k, dimension ρ | Lines 57–60 specify a bilinear associative product on a k-module, with no unit required. | `Paths.assoc`, `paths_rank`, `assoc_iff_mathlib` |
| Class three and one-dimensional third layer | Lines 18–19 and 61–62 take the span of all left-normed triples. It has rank one and annihilates on both sides. Thus triples survive and products of length four vanish, using associativity or the Lie lower central series convention. | `Paths.diagonal`, `Paths.layer`, `Paths.top_killed`, `cubic` |
| Algebra upper bound on the guest itself | Lines 20–28 and 63–70 give a surjective homomorphism to a two-step quotient of the same variety with two-sided annihilator kernel. A single basis indexed by ρ generates it, with a deletion endomorphism killing that basis. | `oneAlgebra`, `quotient_law`, `one_algebra_basis` |
| No embedding into any smaller-block extension | Lines 29–46 and 71–86 quantify over each host, quotient, quotient map, partition and ordinary product-preserving k-linear map. They rule out injectivity. | `Block.diagonal_support`, `alg_obstruction`, `algebra_exclusion` |
| Group of size ρ and exponent p for p > 3 | Lines 97–100 specify prime p > 3, exact `Monoid.exponent`, nilpotency class three and order p for γ₃. The prime convention is the one used with 𝔽ₚ on lines 2083–2091 of the TeX. | `UTri.card_eq`, `UTri.pow_prime`, `UTri.thirdOrder`, `group_exact` |
| Group upper bound on the guest itself | Lines 101–104 give a surjection with central kernel and two-step target. The one block is indexed bijectively by ρ and admits the trivial endomorphism. | `UTri.oneGroup`, `one_group_bijective` |
| Group lower bound for arbitrary host exponent | Lines 105–112 allow arbitrary groups H and Q with a central extension map to the two-step base. All ordinary group homomorphisms from the guest fail to be injective. | `GroupBase.keep`, `no_small_diagonal`, `group_obstruction` |
| Whole-block deletion and nonuniform strict bounds | Lines 39–45, 79–85 and 108–111 impose a deletion endomorphism for each fibre of the block map. Each fibre has cardinal strictly below ρ. | `Block.project`, `GroupBase.retain`, `small_blocks` |

## Scope checks

The host universe is independent of the guest universe. The field and guest share a universe, with no cardinal inequality between the field and ρ. Lie alternation is imposed directly, including in characteristic two. The algebra hypotheses generate under zero, addition, scalar multiplication and the product. Individual generators need not be deletable. The proof imposes no finiteness, independence, coordinate preservation or common bound below ρ on a proposed host presentation. The lower statements quantify over unmarked embeddings. In particular the guest's kernel need not be respected.

A surjection with a central or annihilating kernel describes an extension. In the Lie case alternation makes the two-sided condition equivalent to centrality. The host class includes, for example, the identity projections of abelian groups and zero-product vector spaces with singleton blocks on free generators. The existential upper and lower conclusions concern the same witness in each case.

## Proof correspondence

The statement is existential. This proof uses the strictly upper triangular path algebra on four successive spaces of dimensions 1, ρ, 1, 1, its alternating commutator, and the associated unitriangular group over 𝔽ₚ. The TeX proof uses symmetric matrices for Lie algebras, a path with middle dimensions ρ, ρ for associative algebras, and BCH for groups. The proof here requires one surviving noncentral middle element.

For the first two arrows take matched coordinate vectors indexed by i and j. Their product or commutator is trivial off the diagonal and equals the same element w on the diagonal. The last arrow acts nontrivially on w. Thus an embedding followed by the host quotient cannot kill w. Its image uses finitely many blocks. Keeping these blocks preserves the entire diagonal. Their union still has fewer than ρ generators, even for singular ρ.

For algebras the retained left multiplications are linearly independent by evaluation on the matching right inputs. But in a two-step base they lie in the span of the retained generators' left multiplications. For groups an infinite generating set gives a subgroup of at most its own cardinality. For a finite generating set, simultaneously reading commutators against the projected columns gives a finitely generated abelian image killed by p, hence a finite image. The diagonal distinguishes ρ elements in that image. This last step uses the exponent of the projected guest columns alone.

## Public results reused

The public imports in `WGroupCut` and `WGroupRank` supply `InvariantsUniversality.Deletion.DeletableGenerators.word_support`, `IU.Root.Ch17.JointGroups.ClassTwo.mul_commutator_left`, `ClassTwo.mul_commutator_right` and `subgroup_closure_card_le`. The public source paths, Git blob identities and direct dependencies are in `public.tsv`. All 15 modules in the transitive public closure were loaded from prior checked objects. The separate §15.8.1 archive was preserved byte-for-byte.

## Checks

Lean 4.35.0 accepted all 23 new source modules. A separate replay in Lean’s kernel accepted 187 constants, including generated declarations. The 96 named axiom reports cover all 60 named theorems, 33 definitions, two structures and one abbreviation. Each of the four endpoints uses only `propext`, `Classical.choice` and `Quot.sound`. There is no remaining implication of the numbered theorem.
