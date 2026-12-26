# Invariants and Universality §10.7.7 • Provider work

**Partial.** Neither `IU1077.MonsterExists` nor `IU1077.KazhdanExists` has a closed proof in this delta. It adds no assertion of `IU1077.Printed`. The old theorem `IU1077.properties` is unchanged. The actual property (T) proof here applies to the presented group, its specified finite-index kernel, and every quotient of that kernel. Infinitude, simplicity and quasi-finiteness of a suitable quotient remain open.

## Source identity

* [Corollary and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-main-decoder.tex#L318-L372), Git blob `59e9425ed508f4fb50128c1a298659189488209e`, SHA-256 `ff712244c78b79a0df3f35002fed3f0492d8e520651b8cc16b270fe0b5775946`.
* [Unchanged base manifest](https://github.com/shalunov/math/blob/def0cac758365d5cfe9af6a6ee9bc4da5db27d27/invariants-and-universality/lean/preserved-codex/1077-conditional/replay-source-order.tsv). The included `base-order.tsv` gives the exact paths, module order, Git blobs and SHA-256 values for all 47 base sources. Each public file was compared byte-for-byte with the corresponding warm source, including the five imported public originals. The earlier package `IU-10.7.7-Thomas-partial-Lean435.tar.gz` has SHA-256 `d4b0d463a7b341e9e80a9384a4dabafa274e612e265882b56e84d94826f1067e`.
* Lean 4.35.0, Git `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. See `toolchain.txt` for the other pins. No paper or new axiom is a Lean import.

## Checks

The exact dependency order is `base-order.tsv` followed by `order`. Only the new modules are checked by `verify.sh`. Use the original checked base objects and the pinned Mathlib object tree on LEAN_PATH. In an unpacked copy, run `sha256sum -c SHA256SUMS` before generating any logs. Then run `bash verify.sh` to check the delta into a new directory. This regenerates the transcripts. All input files are ordinary Lean or text. No generated objects are required from this delta.

`src/Heads1077.lean` is the initial inspection of the unchanged target heads. Its output is `receipts/heads.log`. The 31 new modules and the final audit each have a strict trust-zero compiler transcript, source and object digests, and an individual named leanchecker transcript. The fresh kernel checks replay the requested module from its imported environment. No full dependency replay is required. `IU1077LinkCounts` uses a larger stack for kernel evaluation of the finite tables. The source of `Audit1077Providers` prints the main types and their dependencies, checks the expanded axiom set for every new declaration including auxiliaries, and fails if any of the 31 modules is absent. It passed on 723 declarations with only propext, Classical.choice and Quot.sound permitted.

## Computed group and property (T)

The presentation in `IU1077Caprace` uses all five generators and 17 defining words of [Caprace, Theorem 1](https://ems.press/content/serial-article-files/44370?nt=1). The PDF SHA-256 is `42cc0b4f2ae0b742aff5093a8b631853238e1b1e1ca29e6b3423306dee60d6a3`. The two maps fixing one vertex group and annihilating the other are idempotent endomorphisms. Their product has finite image by the normal forms in `IU1077CapIndex`. The seed is its kernel. `IU1077VertexKernel` proves that this kernel intersects every conjugate of each local group trivially. The two retractions separate the two commuting factors at each of the nine remaining vertices. Schreier's lemma yields `Cap.seed_fg`.

A direct weighted link calculation replaces the external spectral criterion. Let T be the sum over the nine reflections and S the sum over the nine seven-term cyclic lists. R is the sum over the rotations and U the 343-term sum over Heisenberg normal forms. `IU1077LinkCounts` proves the difference-table and quadrangle-table permutations by kernel reduction with a proved permutation-preserving radix partition. `IU1077LinkWords` and `IU1077Vertex` transport them to equalities of operator sums on the actual presentation. They give T² = 8I + R and S² = 14S + 9U. There is no assumption that an abstract building exists.

For v orthogonal to the first vertex fixed space, the T contribution is at most 3 times the squared norm. The S bound uses the squared norm of Sv − 14v. For v = u − w with u fixed at the first vertex and w fixed at the second, each mixed commutation relation gives a lower bound. Summing them yields the angle estimate 2‖v‖² ≤ 63‖P_B v‖² when u = P_A w. Alternating projections decrease the error by a factor of at most 99/100. The series estimate and completeness give a common fixed vector. The union of the two vertex word lists and constant 1/300 ensure that it is nonzero.

Theorems `IU1077.Cap.property` and `IU1077.Cap.kernel_property` have no assumptions. The latter uses the genuine induced unitary representation on a finite Hilbert direct sum in `IU1077Induction` and `IU1077Transport`. `Cap.seed_quotient_property` proves property (T) on every limit in the alternating construction by pullback.

## Quotient operations

`IU1077Relations` and `IU1077Alternating` define the two quotient operations on the common source group, starting with the trivial kernel. Choices contain words, lists, integers and optional expressions for the alphabet in the selected subgroup. No geometric property is a field of Choices. The odd stage uses an odd exponent of the selected root, with no added relation for an element already of finite order. The even step can add relations expressing each generator by a chosen element of the selected subgroup. The stage kernel, quotient equivalence, finite order under the power-containment condition, and surjectivity of the forced subgroup are proved.

`IU1077Tower`, `IU1077Protect` and `IU1077Words` give the directed union, eventual equality in both directions, universal map, enumerations, finite balls, and finite tests containing i conjugates of each of the first i+1 surviving elements at stage i. The next-map injectivity tests suffice for survival in the limit. Infinite ICC stages satisfying these tests yield an infinite ICC limit. `icc_simple` proves simplicity given infinitude, ICC and quasi-finiteness.

`IU1077LocallyFinite` proves the finite-generation part using virtual cyclicity on skipped steps. `IU1077LiftFinite` lifts an entire finite multiplication table to all sufficiently late stages with a prescribed source lift of one element. Thus any infinite locally finite proper subgroup forces arbitrarily large finite stage subgroups through a fixed surviving word. A bound on their sizes, allowed to depend on the word, suffices to exclude this.

References for the open geometric input include [Olshanskii 1993](https://doi.org/10.1142/S0218196793000251), [Kulikova, proof of Theorem 7](https://arxiv.org/abs/2208.02859), and [Ozawa, proof of Theorem 1](https://arxiv.org/abs/math/0210411).

## Monster algebra

`IU1077SignedCells` and `IU1077RelatorBasis` identify the kernel of the integral relator map with counts of finite signed conjugate products equal to one in the original free group. `IU1077Dipoles` proves invariance under Peiffer interchanges and surgery with strict multiset descent on the ranks. `IU1077GradedPaths` allows a shift by a centralizing word at a powered cell and turns lower-rank normal-closure membership into a lower-rank disk. A dependence produces an actual nonempty reduced obstruction with nonzero counts.

`IU1077PairWords` characterizes exponent and the proper subgroup clause by finite words and disks in the very same normal closure. `IU1077RankBridge` identifies the literal N/[F,N], proves that the exponent map reads the exponent-sum column of each relator, and derives infinitely many indices if some p-th power survives at each finite rank and the limit has exponent p.

`IU1077IntegralKernel` and `IU1077RankOmega` construct a basis using triangular pivots over the integers. Beyond the supports of lifts of the two coordinate vectors, every coordinate contributes a pivot in the kernel of a surjection onto the integral plane. `IU1077Exponent` computes the commutator kernel. `IU1077Comparison` identifies the resulting multiplier with the original canonical Hopf quotient by explicit comparison maps. This establishes the algebraic rank computation, without a basis assumption being counted as an actual existence proof.

## First open geometric steps

* **Monster.** The specific 1982 rank recursion on two letters, including the additional Tarski relations, is missing. For that recursion one must prove that a nonempty sphere with nonzero counts admits the graded cancellation used in `graded_obstruction`, or give a geometric reduction implying the same balance directly. The stages must also yield unboundedly many independent relators, an infinite quotient and the finite disk conditions in `exponent_disks` and `proper_iff`. The supplied [1982 paper](https://www.mathnet.ru/eng/al1786) PDF was inaccessible on the final request (HTTP 403). [Ashmanov–Olshanskii](https://www.mathnet.ru/eng/ivm7438) explicitly cites Lemmas 16 and 30 for that presentation. The free Burnside group is not used.
* **Kazhdan quotient.** The first unproved Caprace geometry is developability with unbounded negatively curved development and the resulting finite-subgroup conjugacy into local groups. Algebraic vertex separation by itself does not show all torsion is absent. Infinitude, noncyclicity and word hyperbolicity of the seed, and the geometric choice of long relators preserving the tests, ICC, virtual cyclicity on skipped subgroups and finite subgroup control, remain open. No tower satisfying those conditions is asserted.
* **Endpoint.** Neither of the required existential witnesses has been obtained. No premise-free join is claimed, and there is no new numbered coverage.

Public-release compiler receipts retain original exits, axiom audit and source/object fingerprints; private machine paths are elided and original receipt hashes are stated. Exact Lean files are unchanged.
