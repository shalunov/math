# Walsh–Hadamard rigidity and inner product outside communication PH

An independent argument developed in this project with AI assistance. It uses OpenAI’s published finite-Fourier tensor-price theorem as an input. The parallel work below proves the same communication separation; this note makes no claim of priority or of a stronger separation.

## Significance

This resolves the inner-product question singled out in [*Limits of Preprocessing* (CCC 2020)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.17). Even if two parties can preprocess their inputs arbitrarily, a constant-depth Boolean circuit of quasipolynomial size cannot compute inner product from their local outputs. Equivalently, inner product is outside the communication polynomial hierarchy. This is a complexity-class separation, not just a better numerical rigidity bound. It concerns communication complexity, not the usual computational polynomial hierarchy.

## Development timeline (UTC)

| UTC | Event |
| --- | --- |
| 2026-12-13 22:28:35 | Earliest surviving private written checkpoint already states and derives the inner-product separation. |
| 2026-12-13 22:57:07 | Expanded private written proof saved, including the numerical bounds and transfer argument. |
| 2026-12-13 23:21:11 | Lean 4.33.1 checked the full inner-product separation from the explicit OpenAI spectral-plane hypothesis. The result file and checker log were complete by this time. |
| 2026-12-13 23:21:47 | The private Lean proof archive was saved. |
| 2026-12-14 01:37:56 | GitHub records the creation of [Cao, Qi and Wang’s repository](https://github.com/Gunale0926/walsh-rigidity-lean). |
| 2026-12-14 10:31:51 | A fresh Lean 4.35.0 kernel replay checked both the Walsh rigidity and communication-hierarchy transfer, with the spectral-plane hypothesis still explicit. |
| 2026-12-14 10:34:17 | This independent written argument and timeline were [posted on GitHub](https://github.com/shalunov/math/commit/99712b0c7012b52e61cb7e6d16cbbdcbe29bc5ec). |

The internal milestones are dated by saved artifacts and checker logs, not public events. The original Lean check was complete about 2 hours and 17 minutes before their repository’s recorded creation. These records establish the order of the artifacts, not when their proof was conceived or first circulated, and not public priority.

## Parallel work and verification status

Yang Cao, Haoran Qi and Hanzhi Wang, [*Separating Communication PH from Communication PSPACE via Walsh–Hadamard Rigidity*](https://github.com/Gunale0926/walsh-rigidity-lean/blob/ba6256dbb9ea686c7120bf8efe3d553f3626b0f7/paper.pdf), independently give the same separation and [formalize it in Lean](https://github.com/Gunale0926/walsh-rigidity-lean/blob/ba6256dbb9ea686c7120bf8efe3d553f3626b0f7/proofs/Separation.lean). They use the same OpenAI input and obtain a stronger error bound at rank $2^{\sqrt m}$. We publish our argument as an independent derivation, not as a novelty claim against theirs.

Our Lean 4.35.0 kernel replay checked the Walsh rigidity and communication-PH transfer with the corresponding OpenAI spectral-plane assertion as an explicit hypothesis. The end-to-end replay of our Lean proof with that input discharged is not yet complete. This note is not a Palomar registration.

## 1. The communication result

Given binary vectors $x,y$ of length $m$, the two parties must compute $\operatorname{IP}_m(x,y)=\sum_i x_i y_i\bmod 2$. Give each party arbitrary computational power to preprocess its own input. A referee can use their answers as leaves in an unbounded-fan-in Boolean AND/OR/NOT circuit of constant depth. The question is whether quasipolynomially many gates and leaves, $2^{(\log m)^{O(1)}}$, suffice. This is exactly the rectangle formulation of the communication polynomial hierarchy, $\mathrm{PH}^{cc}$. A rectangle is a predicate $[x\in U][y\in V]$. Each rectangle costs one AND after local preprocessing, and every local predicate is itself a rectangle. Unfolding a circuit of depth $d$ and size $S$ costs at most $(S+1)^{d+1}$ nodes, hence does not change this class.

**Consequence.** Inner product is not in this class. This is the conjecture singled out by Filmus, Ishai, Kaplan and Kindler, [*Limits of Preprocessing*, CCC 2020, p. 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.17/LIPIcs.CCC.2020.17.pdf#page=3). This is **not** a separation of the usual computational polynomial hierarchy. The same method also allows arbitrary gates testing divisibility by a fixed odd prime. The consequence comes from strengthening a low-rank rigidity bound from polylogarithmic rank to superpolylogarithmic rank, keeping a fixed positive error rate.

## 2. Rigidity statement

All logarithms are binary. For an $N\times N$ matrix $A$ over a field $K$, write
$$
R_A(r)=\min_{\operatorname{rank}B\le r}|\{(x,y): A_{xy}\ne B_{xy}\}|.
$$
This counts non-equalities over the field, not sign disagreement. The replacement entries may be arbitrary and the corrupted positions need not have any particular shape.

**Theorem.** Let $G$ be a finite abelian group of order $N$, let $N$ be invertible in $K$, and assume $K$ contains a primitive root of unity of order $\exp G$. Let $F=(\chi(y))_{\chi\in\widehat G,\,y\in G}$ be its full character table, with arbitrary row enumeration. Put $m=\log N$. If $m\ge100$, then
$$
R_F(\lfloor2^{(3/8)\sqrt m}\rfloor)>N^2/100,
\qquad
R_F(\lfloor2^{\sqrt m}\rfloor)>N^2/4096.
$$
One may always work over a splitting extension when the characteristic does not divide $N$. In particular the Walsh–Hadamard matrix $H_m(x,y)=(-1)^{x\cdot y}$ satisfies these bounds over **every** field of characteristic different from two. For the zero/one inner-product matrix the same bounds hold at ranks one smaller: replace a candidate approximation $B$ by $J-2B$, where $J$ is all ones.

## 3. Imported facts and normalization

The geometric input is OpenAI, [*The logarithmic exponent of finite Fourier transforms*, §2](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf), using [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf). For each $N\times N$ matrix $A$ put the tensor
$$ C_A=\sum_{x,y} A_{xy}\, e_x\otimes e_y\otimes e_x\otimes e_y $$
at the top left, top right, bottom left and bottom right corners of a centered rectangle of height $L$ and width $W$. Write $P_A(L,W)$ for its logarithmic price in **one common homogeneous spectral plane** over $K$. The following are the only facts used for the transfer:

1. For $L,W\ge0$,
$$P_A(L,W)\le (L+\sqrt{L^2+W^2})m,\qquad P_F(L,W)=(L+\sqrt{L^2+W^2})m.$$
This is the common-label upper bound and exact character-table saturation, not an inequality only at one thin aspect ratio. See the [rectangle proposition](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/geometry.tex#L153-L163).
2. The collapsed axes satisfy $P_A(0,W)=W\log\operatorname{rank}A$ and $P_A(L,0)=L\log|\operatorname{supp}A|$. Here and below use $\log0=0$ for the zero matrix. The first collapse groups the two copies of each index on one side, giving the rank of $A$. The second groups $(x,y)$ with $(x,y)$, giving a diagonal matrix with entries $A_{xy}$. This is why completely arbitrary corruptions are allowed.
3. Placement is subadditive: $P_A(L+l,W+w)\le P_A(L,W)+P_A(l,w)$. It follows from sublinearity on placements, since the centered coordinates add componentwise.
4. For $L,W>0$,
$$ P_{B+S}(L,W)\le\max(P_B(L,W),P_S(L,W))+L+W.$$
To see the last assertion, fix the placement. Unless the price collapses identically, there is a normalized spectral point $\phi$ and a scale $c>0$ with $P_A=c\log\phi(C_A)$ for nonzero tensors. The phase map is linear and a sum is a restriction of a direct sum, so $\phi(C_{B+S})\le\phi(C_B)+\phi(C_S)$. The scale is the price of the four-leg dimension-two diagonal. Splitting its placement into the two axes gives $c\le L+W$ by its two-point price on each axis. Hence the asserted inequality follows from $u+v\le2\max(u,v)$. If a summand or the sum vanishes the inequality holds directly by nonnegativity. No factor depending on $N$ has been absorbed into the additive term.

Pinned machine-readable references at OpenAI commit [0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra): `SpectralBooks.matrix_spectral_plane`, `FiniteFourier.tangentPlane_fourierPlaneLaws`, `enumerated_fourier_rectanglePrice`, `phaseCommonLabel_le`, `rectanglePrice_subadd`, `fourierPhasePrice_width_zero`, `fourierPhasePrice_height_zero`, and `phasePointValue_add_le`. The applications use tensor restrictions and exact matrix rank; no assumed correspondence between arithmetic and bit complexity is needed.

## 4. The mixed split

Write $F=B+S$, let $r=\operatorname{rank}B$, and $s=|\operatorname{supp}S|$. Take $t=\sqrt m$. At height $t$ and width $w$, collapse both axes of the low-rank term, but split off **only half the height** of the sparse term. Subadditivity and the universal upper price yield
$$
P_B(t,w)\le 2tm+w\log r,\quad
P_S(t,w)\le (t/2)\log s+(t/2+\sqrt{(t/2)^2+w^2})m.
$$
The second bound keeps a genuine, narrower-height rectangle on the residual summand. Fully collapsing both terms would throw away the gain.

Suppose $w\log r\le bt$ and $\log s\le 2m-2(w^2-b)$. Since $\sqrt{(t/2)^2+w^2}\le t/2+w^2/t$, both prices are at most $2tm+bt$. If $g^2<m(w^2-2g)$ and $g\ge0$, squaring gives $m+g<t\sqrt{t^2+w^2}$. Hence $P_F(t,w)>2tm+gt$. This is impossible by item 4 whenever $w\le(g-b-1)t$.

* For error at most $1/100$ and $\log r\le(3/8)t$, use $(w,b,g)=(2,3/4,39/20)$. Indeed $\log100\ge13/2$, $t\ge10$ and $(39/20)^2<100(4-39/10)$.
* For error at most $1/4096$ and $\log r\le t$, use $(w,b,g)=(3,3,43/10)$. Here $\log4096=12$ and $(43/10)^2<100(9-43/5)$.

This proves both finite bounds.

## 5. Direct communication transfer

Here is a self-contained deterministic version of the Razborov–Smolensky approximation argument. It uses no purported equivalence between exact rank, real sign rank or threshold complexity. It only needs $\mathbb F_3$.

Fix an input-pair space of size $M$. In a NOR formula with fan-in at most $w$ and depth at most $d$ over rectangle predicates, fix an integer $k\ge1$. Each leaf is exact rank at most one. Suppose the $w$ children of a node have approximants $A_i$ of rank at most $r$. A point is active if the vector of $w$ values there is nonzero. There is a linear combination $U=\sum_i c_i A_i$, $c_i\in\{0,1\}$, vanishing at at most half the active points in any prescribed subset of points. Indeed, use independent bits: condition at each active point on all but one coordinate whose value there is nonzero. At most one choice of that bit can give zero. Averaging gives existence. Equivalently, fix the coefficients inductively: for the first child, recursively handle the points where it vanishes, then choose its coefficient to minimize remaining failures elsewhere.

Apply the same argument $k$ times to the still-undetected active points. Then
$$ B=\prod_{j=1}^k (1-U_j^2) $$
is the NOR of the $A_i$ on all but at most $2^{-k}M$ points. Here the operations are entrywise; each nonzero element of $\mathbb F_3$ squares to 1. This approximates the true NOR except on the union of those failures and the errors of its children. Rank is subadditive under sums and submultiplicative under entrywise products, by expanding separated products of row and column functions. Thus the error fraction is at most $(w+1)^d/2^k$ and the rank at most $r_d$ with
$$
r_0=1,\qquad r_{j+1}=(1+(wr_j)^2)^k.
$$
For $w\le2^k$, induction gives $r_d\le2^{(8k)^{d+1}}$ (a deliberately loose bound). Choose $\ell\ge1$ with $w\le2^\ell$ and $k=(2d+8)\ell$. Error is then below $1/100$. For any fixed $d$ and $\ell=(\log m)^{O(1)}$, the rank bound plus one is eventually below $2^{(3/8)\sqrt m}$. Since NOR is a complete basis with constant overhead in depth for AND, OR, NOT, applying this to $\operatorname{IP}_m$ contradicts §2. This also gives the quantitative lower bound $w\ge2^{\Omega_d(m^{1/(2d+2)})}$ for fixed NOR depth $d$ and sufficiently large $m$.

The conventional communication protocol definition gives the same conclusion: expand the fixed number of alternating polylogarithmic quantifier blocks into AND/OR gates and expand the final deterministic polylogarithmic protocol into an OR of accepting transcript rectangles. Conversely a bounded-depth formula can be evaluated by alternating choices of child indices and a final rectangle test. For comparison, see Wunderlich, [*On a Theorem of Razborov*, Theorem 6.16](https://eccc.weizmann.ac.il/report/2010/086/). The revised [*A note on a problem in communication complexity*](https://arxiv.org/abs/1205.0903v2) treats different classes; its unbounded-error discussion does not itself establish this result.

## References and scope

- [Filmus, Ishai, Kaplan and Kindler, *Limits of Preprocessing*, CCC 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.17) states the communication question.
- [Alman, *Superlogarithmic-Rank Matrix Rigidity for the Walsh–Hadamard Transform*](https://arxiv.org/abs/2608.06592) gives a one-percent lower bound at rank $\lfloor m^2/80\rfloor$ over $\mathbb F_3$.
- The low-rank bounds here do not address Valiant’s near-linear-rank rigidity problem.
