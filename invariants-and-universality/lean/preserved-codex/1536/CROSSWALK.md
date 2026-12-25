# Remark §15.3.6 over countable principal ideal domains

**Status.** Both universality theorems in the requested scope and the auxiliary constructions have checked proofs. There is one necessary qualification to an explanatory sentence. In line 410, “each $R/(a)$” in $K/R$ requires $a≠0$. Lean proves the biconditional and also handles the free cyclic type in $K$. Neither theorem needs a changed hypothesis. The group assertions in §15.1.1 and the separate coefficient lemma at lines 383–403 are outside the requested scope.

[Original source, fixed revision](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L405-L419). Git blob `3405598aa5649ec089a6998847d2ebdaf4b58f4c`, SHA-256 `3118fea61b1a720120e929f19cc34d9c648efa93a2412ccbaee0079eb77fda4f`. Line numbers below refer to this file. Lean files are relative to `PID/` and names are in `PIDVariant`.

## Statements and conventions

Import `PID.Variant`. The two main results are `uni_variant` and `variant_minima` in `Endpoints.lean`. The umbrella receipt shows their complete elaborated types. Throughout, $a=λ$ and $b=κ$ for the cardinal parameters, with $ℵ₀≤a≤b$. The type $R$ and the carriers live in an arbitrary universe $u$ with cardinals in that universe. The endpoint has precisely the ring assumptions `[CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Countable R]`. This includes finite and countably infinite fields. No regularity, finite generation, common exponent of the guests or prescribed characteristic is required.

| TeX lines | Checked formulation |
|---|---|
| 49–55 | `Types.lean` 13–82, `Binary.lean` 15–30, `Single.lean` 12–46 and `Product.lean` 12–33 use actual carriers with size bounded separately on each sort. A cover of size at most $q$ has an index type of cardinal at most $q$ and a host for each index. For every guest, one such index and one embedding work for the entire structure. |
| 49–53 | `Minimum.lean` transfers guest structures along equivalences onto subsets of a fixed carrier and proves nonemptiness of the admissible family sizes. `Endpoints.lean` 57, `variant_minima`, proves `IsLeast` for every displayed number. Thus each infimum is a cover size and is minimal. At this size a witnessing family cannot have a smaller index cardinal. |
| 64–69 | `WeakLower.lean` 13–33 defines $W_r$ on the ordinal representatives of $a,b$. The $r$ input labels are arbitrary functions and the common output label is injective. `WeakReceives` is the printed equation with its sides interchanged. |
| 86–88 | `Single.lean` 12–46 uses one sort for each ordered input and a distinct output. Each carries an abelian group with an $R$-module structure. Its operation is a Mathlib `MultilinearMap R`. `multiTensor_cover_iff_sorted` and `pureMultiTensor_cover_iff_sorted` prove both directions at every family size. |
| 93–96, 99–102 | `Tables.lean` 51, `tables_tensors_exact`, proves $W_r≤T_r≤T_r^{pure}$ at every pair of bounds for $r≥2$, and both numbers equal $W_r$ if $κ^{ℵ₀}=κ$. The positive-arity lemma `multiTensor_weak_eq` also works for $r=1$. |
| 108–112 | `Tables.lean` 31, `exact_no_output_reused_tensor_family`, treats one fixed family simultaneously under the same arithmetic. `HasLargestArity` is a bound on every symbol plus attainment, hence nonemptiness. `NoOutputReused` compares every output with every position of every operation. Input sorts may repeat and output sorts may be shared. Finite or countably many sorts and symbols, all positive finite arities including unary, are covered. Both module numbers equal $W_r$. |
| 158–165 | `Signature`, `Sets`, `Tensors` and the three receives predicates in `Types.lean` impose a single common map on every occurrence of a sort, with nonempty sets and no operation identities beyond the required multilinearity on modules. Every tensor sort has `AddCommGroup` and `Module R`. Input types depend on positions. The signature may be empty, have unused sorts, have unbounded finite arities, or have cycles. `Binary` uses the same injection on both inputs and the output of one arbitrary binary operation. |
| 167–172 | `Endpoints.lean` 19, `preserving_signature_exact`, proves $m_Σ≤t_Σ≤t_Σ^{pure}≤M$ without arithmetic assumptions. If $κ^{ℵ₀}=κ$, then $m_Σ=t_Σ=t_Σ^{pure}$. `Tables.lean` 19 also gives the equivalences for each cover size. |
| 164–165, 173–177 | `Return.lean` 13–23 encodes the directed input-to-output graph. `SortedRoute.start` permits length zero. `SortedReturns` asks for two distinct **positions** of the same operation, including positions of the same sort. The final part of `preserving_signature_exact` makes all three numbers equal to $M$ under this condition at every pair of bounds. |
| 175–177 | `Endpoints.lean` 39, 46 proves `binary_algebra_number` and `product_number`. `Product.lean` converts in both directions between one binary multilinear map and an actual `NonUnitalNonAssocRing` with $R$-module structure and the two scalar laws. The same multiplicative linear injection is used in both versions. |
| 176–177 | `Smith.lean` 35 defines purity by injectivity and reflection of solutions to every finite rectangular linear system over $R$, including empty dimensions. All sorted and product conclusions allow this requirement. The tensor consequences in §15.1.1 also have pure versions. |
| 405–406 | `Endpoints.lean` 76, `uni_variant`, combines these conclusions. Neither earlier theorem nor any source in the pinned checkout is modified. No result in a specialized ℤ receipt is used as evidence for a general PID theorem. |

## The PID constructions in lines 407–419

| TeX lines | Construction and proof |
|---|---|
| 407, 125–139 | `Exhaust.lean` 16–36, 40–76 gives a surjective enumeration of the nonzero scalars, allowing repetitions, and its finite partial products $d_n$. These stay nonzero, grow by divisibility and eventually absorb every nonzero scalar. The span $F$ of a maximal linearly independent set is free and every element has a multiple in $F$. The inverse images of $F$ under multiplication by $d_n$ form an increasing exhaustion. |
| 130–139 | `Pivot.lean`, `freeSubmoduleOfFinsupp`, proves freeness of a submodule of a free module of arbitrary rank by well-ordering the coordinates and eliminating the greatest nonzero coordinate using principal ideals. The theorem `stage_split` in `Exhaust.lean` uses the range of multiplication into $F$, a projective lift and the kernel killed by $d_n$. `Stages.lean` 55, 70 assembles `cyclic_stages`, including the free type $R/(0)$, and bounds the generator index sets. There is no global splitting assumption on the original module. |
| 408–410, 141–144 | `FractionBasic.lean` constructs `FractionRing R` and its quotient by the image of $R$. For $a≠0$, the map on representatives is $x↦[x/a]$ with kernel $(a)$. Divisibility gives Baer extensions. `Variant.lean` 8 proves `residue_iff`. `Common.lean` 12, `zero_residue`, embeds the free type in $K$ and rules out an embedding into the torsion module $K/R$. |
| 411–412 | `FractionPrimary.lean`, `FractionTorsionHull.lean`, `FractionHull.lean` prove the hull statement, including existence, uniqueness over the given module and classification as copies of $K$ and primary components of $K/R$. `IsHull` requires an injective map with essential image and an injective target. `fraction_only` gives copies of $K$ alone for fields. |
| 412–415 | `FractionSocle.lean` uses an irreducible divisor of an annihilator to hit the socle nontrivially and extends the embedding of its simple summands by injectivity. `Fraction.lean` localizes the torsion-free quotient and combines the two maps. `FractionCogenerator.lean` gives separation, injectivity and the exact cardinality of $α→₀(K×K/R)$ for infinite $α$ bounding the module. See `FRACTION.md` for the precise declarations of both arguments. These are independent checked results. The actual universality proof uses the cyclic exhaustion and common pure-injective module. |
| 416 | `Bounded.lean` 62 uses Mathlib’s `Submodule.isInternal_prime_power_torsion_of_is_torsion_by_ideal` on the nonzero annihilating ideal, with its finite set of prime factors. It does not assume a finitely generated module. |
| 417–418 | `BoundedLayer.lean` 18, 52 works with exponent $e+1$ in place of $e$. Choose a basis for $p^eM$ over $R/(p)$, lift it and extend by linear combination over $R/(p^{e+1})$. Independence on the top layer detects the kernel by descent. The resulting indexed sum has unrestricted multiplicity. |
| 418–419 | `BoundedBaer.lean` 21, 50, 76 lifts an ideal of $R/(a)$ to $(d)$, writes $a=db$ and factors the value of the generator as a multiple of $d$ since it is killed by $b$. The factor is chosen with finite support. Sending $1$ to it gives the Baer extension over the quotient. `split_longest_layer` supplies the retraction and shows the quotient is killed by $p^e$. `Bounded.lean` 21, 49, 83 inducts, flattens the sums and proves `bounded_decomposition` for every module annihilated by one nonzero scalar. |
| 419, 197–202 | `Smith.lean` 73, 107 applies Mathlib’s `Submodule.smithNormalForm` to the row span inside the finite free coefficient module. Solving one nonzero scalar equation per diagonal entry produces the lift on the row span. `pure_of_scalar` and `PureLinearEmbedding.scalar` connect the scalar test to full finite-matrix solvability. Only the coefficient dimension is finite. |

## The common module and both uniform proofs

| TeX lines | Construction and proof |
|---|---|
| 146–151, 188–202 | `SmithSequence.lean` takes the module quotient by eventually zero sequences. `SmithStages.lean` pads stage embeddings by zero, proves eventual agreement, injectivity and purity by a sufficiently late stage. `Word.lean` 12–45 puts a split copy of each stage in the direct sum indexed by $Y×R$ with order given by the second coordinate. `Common.lean` 29, `common_module`, takes $Y$ of size $κ$ and obtains one $H$ of size at most $κ^{ℵ₀}$ for all modules of size at most $κ$, with pure-injectivity and a diagonal retraction. |
| 204–212 | `SmithPP.lean` 19–61, 91–165 records the finite matrices defining one-variable projections. Intersecting fibers of the same shape agree by subtracting and adding witnesses. There are countably many shapes over a countable ring. Choose at each coordinate the longest prefix up to that coordinate certified ready by the eventual bounds. Its length tends to infinity. |
| 214–219 | `SmithCompactness.lean` 147, 190, 234–323 uses one-variable extensions and Zorn’s lemma on consistent partial assignments, with finite character at unions of chains. Finite rows transfer along pure embeddings. The extension equations give `reduced_pure_injective`. Applying this to the pure diagonal gives `reduced_diagonal_retract`. |
| 180–183, 362–364 | `Lower.lean` 18–72 uses direct sums of the free cyclic type on each guest set and extends from basis tuples by multilinearity. Forget the host's module structure and restrict to original generators to obtain `TensorCover.toSet`. In `WeakLower.lean`, `SetCover.toWeak` and `TensorCover.toWeak` read a named operation using the injective output map. |
| 225–240 | `Binary.lean` 50–123 uses the first position to read a pair of naturals, duplicates every symbol countably many times and decodes on countable powers. `Closed.lean` 15–79 guesses all distinguished symbols simultaneously. Under $κ^{ℵ₀}=κ$ there are at most $κ$ guesses. `closed_to_pure` preserves the family bound. |
| 242–254 | `Binary.lean` 130–359 uses distinct constructors for tags, names and prefixes. The tag recurrence starts at the seed. A reserved product initializes an empty prefix before folding over the arguments. Separate products denote constants. `seedBinaryGuest_reads` recovers all interpretations from one embedding and the seed image. |
| 183–186, 256–266, 419 | `Word.lean`, `Thread.lean` 15–66 and `Program.lean` 13–34 use stage-tagged generators, element names and a disjoint alphabet `Option (R × R)` for end or (order, coefficient). Each term has a generator and a marker. Finite lists are padded. At each output stage where the value is absent the list is empty. The operation indices include the input stage, output stage and letter position. No closure of the input stage under the operations is needed. |
| 268–282 | `Thread.lean` 51–66 proves the pure stage embedding and decoding of the chosen messages. The function `read` in `Word.lean` takes zero if a tape is outside the encoding range. `Realize.lean` 14–55 clips a proposed value to zero unless all cyclic relations hold. `Cyclic.lean` 83, 116 proves multilinear uniqueness and extension by currying for finite lists of arbitrary direct sums. On the chosen generators all relations already hold. |
| 283–291 | `SmithGlue.lean` 25–101 descends coordinatewise multilinear evaluation to the sequence quotient and composes with the linear retraction. `Realize.lean` 60, `realize_matches`, and `Program.lean` 36, `run_reads`, prove agreement for all symbols, using the same stage embedding for every occurrence of a sort. |
| 293–302 | `Upper.lean` adds unary queries for all element names. `Cut.lean` 14 and `SmithClosure.lean` 102 close only the possible decoded candidates under the module laws and finitary operations, using one ambient module for all sorts. The closure has size at most $κ$ and contains the embedded guest. Purity persists by restriction of the codomain. `SmithAggregate.lean` and `Program.lean` 55 combine guesses by direct sums with zero mixed terms. `binary_to_pure` in `Upper.lean` 71 needs no arithmetic assumption. |
| 304–318 | `Return.lean` builds a tree by shortest distance from the output sort. Each selected incoming edge is evaluated with dummy arguments, and the root has no incoming tree edge. `returnTerm_recovers` recovers the binary product. `binary_cover_of_sorted_return` combines at most $κ$ guesses for the finitely many dummy images in one host. `Minimum.lean` concludes `set_number_return`. |
| 366–377 | `Weak.lean` tags blocks by symbol, pads shorter operations with dummy letters and packs the whole family into one array. Each input profile retains an identifier plus the labels for all occurrences. The first position supplies padding labels. Each output sort has its own copy of the profile carrier, so its raw color codes may be reused across distinct sorts. The common output injection is coherent on every repetition. Conversely, `SetCover.toWeak` realizes an arbitrary array on the maximal-arity symbol using the same palette as each carrier, even for repeated sorts. `weak_cover_iff_set` compares the covers at each size, and `Tables.lean` combines this with the sorted theorem. |

## Immutable inputs

The pinned [Lean directory](https://github.com/shalunov/math/tree/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/lean) was used for definitions, proof architecture and evidence comparison. The accepted display at `verified/JointGroupsSameSigDisplayExact.lean` lines 42 and 84 maps to `Endpoints.lean`. The two follow-ups in `verified/followup/`, `JointGroupsTablesTensorsGroupsExact.lean` line 84 (tensor components) and `JointGroupsSortedWeakFamilyExact.lean` lines 22 and 32, map to `Tables.lean`, `WeakLower.lean` and `Weak.lean`. The bounded, integer-system and pure-extension files map respectively to `Bounded*.lean`, `Smith.lean` and `SmithCompactness.lean`. The sorted decoding and path arguments adapt the set-theoretic source files credited in `Binary.lean` and `Return.lean`.

`pins/verified.txt` records the source and manifest hashes. `pins/inventory-check.txt` verifies all 269 dependency rows and all 198 public records against the original checkout and its archived receipts. This is a read-only consistency check. The original sources were neither imported nor recompiled. New Lean imports are given by `audit/order.tsv` and `imports.tsv`.

## Printed lines for comparison

The following extracts use the pinned TeX line numbers. The two displayed tensor subexpressions omit the neighboring group assertions and their punctuation.

### §15.3.6 · Variants

```tex
405  \begin{remark}[Variants]\label{uni:variant}
406  Theorems~\ref{uni:same-sig} and~\ref{uni:main} (tensor assertions) hold over every countable principal ideal domain $R$.
407  Use partial products of an enumeration of its nonzero elements, the
408  structure theorem for bounded torsion modules over a PID, and copies of
409  $K\oplus K/R$ for the fraction field $K$. For clarity, the latter choice
410  works because $K/R$ contains a copy of each $R/(a)$ and is divisible.
411  The injective hull of a module over a PID is a sum of copies of $K$ and
412  the primary parts of $K/R$ (over a field use $K$ alone). Alternatively,
413  embed the torsion into copies of $K/R$ by embedding the socle first and
414  extending by injectivity. The socle meets every nonzero torsion submodule.
415  Add the rationalized torsion-free quotient to separate the remaining points.
416  For the bounded decomposition, split into the finitely many primary parts.
417  In a module killed by $p^e$, lift a basis of $p^{e-1}M$ to obtain a direct
418  sum of $R/(p^e)$'s. This sum is injective over $R/(p^e)$ by Baer's criterion
419  on its principal ideals, so splits off. Induct on $e$. The cyclic construction of Theorem~\ref{uni:same-sig} now works verbatim, using Smith normal form over the PID and a countable alphabet for its coefficients.
```

### §15.3.1 · Preserving the signature

```tex
158  Let $\Sigma$ be a finite or countable many-sorted signature of operations of
159  positive finite arities. Write $m_\Sigma$ for the universality number of arbitrary nonempty sets with these operations on each prescribed profile of sorts, using one injection per sort intertwining
160  all operations. Write $t_\Sigma$ for the corresponding universality number on
161  abelian groups with separately additive operations. Neither problem
162  imposes further identities on the operations. Let $M$ be the universality number
163  for a single binary operation on one set, with a common embedding
164  on inputs and output. Draw arrows from each input sort to the
165  output. A path of length zero is allowed.
166  
167  \begin{theorem}[Preserving the signature]\label{uni:same-sig}
168  For every such $\Sigma$ and all infinite $\lambda\le\kappa$,
169  \[
170                 m_\Sigma\le t_\Sigma\le M .
171  \]
172  If $\kappa^\omega=\kappa$ the first inequality is equality.
173  If the output sort of some operation has paths back to two distinct
174  input positions of that operation, \emph{both} are equalities at
175  all size bounds. In particular the universality number of nonunital
176  nonassociative rings is exactly $M$. In all these assertions one
177  may require the additive embeddings to be pure.
```

### §15.1.1 · Tensor clauses

```tex
49  Fix infinite cardinals $\lambda\le\kappa$ and a finite $r\ge2$.
86  An integral tensor is an $r$-additive map $a:\prod_i A_i\to C$ of arbitrary
87  abelian groups. The ordered input sorts and output sort embed by monomorphisms
88  commuting with $a$. Write $\T_r$ for this universality number.
93  \begin{theorem}[Tables, tensors and groups]\label{uni:main}
94  For all infinite $\lambda\le\kappa$,
96    \W_r\le\T_r
99  If $\kappa^\omega=\kappa$, then
101  \T_r=\W_r
108  For any fixed nonempty finite family of multilinear maps with largest arity
109  $r$, sharing input sorts or output sorts in any pattern, the universality number is
110  $\W_r$ under the same arithmetic, provided no output sort is used as an input.
111  Here maps have positive arity. The assertion also holds for countably many
112  maps of bounded arity with a largest arity $r$.
```
