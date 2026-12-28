# General pairs in every characteristic

**Theorem.** Both statements of [general-pairs.md](general-pairs.md) hold over a sufficiently large algebraically closed field of *every* characteristic. In particular all its resulting degree bounds, including exact cases, hold over all infinite fields. There is no excluded prime, even among the divisors of $r$.

We give an argument for interpolation that does not require transferring the complex theorem on general Fourier–Mukai transforms to a new characteristic. It follows the ideas of [Yoshioka, Theorem 2.1 and its proof](https://arxiv.org/pdf/math/0605190#page=3), with special features of the rank-one source and the product of elliptic curves making the argument shorter. In particular the dimension estimate for the two semistable sheaves will be proved using only finite-length modules. This argument also gives another proof in characteristic zero.

## Data

Choose an ordinary elliptic curve $E$ with endomorphism ring $\mathbb Z$, as in [characteristics.md](characteristics.md), and use the same elliptic equivalences and determinant coordinates. We retain the notation of [interpolation.md](interpolation.md), including $\Phi:D^b(X)\to D^b(Y)$ for the product transform. Here $X$ and $Y$ are products of two copies of $E$. Work with general *ordered* distinct points $Z=(z_1,\ldots,z_r)$ of $X$ and $M\in\widehat X=\operatorname{Pic}^0(X)$. Suppose paired evaluation fails generically. Put
$$
     C=\Phi(I_Z\otimes M),\qquad K=H^0(C),\qquad J=H^1(C).
$$
Twisting by $M$ just reparametrizes the evaluation and twists its source and target by a common degree-zero line. Again $C$ is the complex of two bundles of the same rank in degrees 0 and 1, and both $K$ and $J$ have the same positive rank. All the numerical data used for the two ambient bundles in [interpolation.md](interpolation.md) still apply.

The parameter space of ordered points and the twist is open in the abelian variety $X^r\times\widehat X$. A rational map from it to an abelian variety, invariant under permutation of the points, has the form
$$
             c+\psi(z_1+\cdots+z_r)+\eta(M)                       \tag{1}
$$
for a constant and two homomorphisms. Indeed a rational map from a smooth variety to an abelian variety extends, and a morphism between abelian varieties is a homomorphism up to translation by rigidity. See [Milne, Abelian Varieties, §3](https://wstein.org/edu/Fall2003/252/references/milne-abvar/Milne-Abelian_Varieties.pdf). Symmetry makes the homomorphisms on the $r$ factors identical. Consequently the image has dimension at most four, and simultaneous translation of all the points by $z$ changes the value by $r\psi(z)$.

For a complex $D$ on a product surface $S=E^2$ use the two line bundle parameters
$$
        \alpha(D)=(\det D,\det\mathcal F D),
$$
where $\mathcal F$ denotes the usual Poincaré transform. Fix origins in the required Picard components. Write $\operatorname{ch}(D)=(t,H,s)$ in rank, symmetric matrix and top character. Identify the dual using the product polarization, with $P_y$ the line corresponding to $y$. The change in $\alpha$ on replacing $D$ by $t_{-x}^*D\otimes P_y$ is
$$
             (-Hx+ty,\ sx-\operatorname{adj}(H)y).                \tag{2}
$$
Here the convention is that the polarization sends $x$ to $t_x^*\mathcal O(0)\otimes\mathcal O(0)^{-1}$ on a curve. Indeed the transform interchanges the two operations with a sign, and has character $(s,-\operatorname{adj}(H),t)$. The latter formula follows on exterior products from the two elliptic transforms. For the mixed term one may test the diagonal sheaf, which goes to the shifted structure sheaf of the antidiagonal by restriction of the Poincaré bundle and base change. Formula (2) is integral and uses no differential. For $t\ne0$ its image dimension is four when $ts\ne\det H$ and two otherwise, by the rank over $\mathbb Q$ of the displayed block matrix. This computes the dimension in every characteristic by Smith normal form and finiteness of nonzero integer multiplications. For a nonzero torsion sheaf the image has dimension at least two. Indeed either $H\ne0$, so the ranks of $H$ and $\operatorname{adj}(H)$ are both positive, or $H=0$ and $s>0$.

## Two deformation facts

We spell out why separate variations of objects on $Y$ give variations coming from the rank-one family on $X$.

1. In a flat family of pairs $A,B$ of sheaves on the surface, any given class of $\operatorname{Ext}^2(B,A)$ on a fiber extends locally on the parameter base. A class of $\operatorname{Ext}^1(B,A)$ does so if $\operatorname{Ext}^2(B,A)=0$ on that fiber. It suffices to use smooth affine parameter neighborhoods here. Relative derived Hom followed by proper pushforward is a perfect complex with fiber amplitude $[0,2]$, by base change and smoothness of the surface. Locally represent it by three vector bundles in these degrees, cancelling invertible differentials. In degree two lift any representative. In degree one the last differential is surjective near the given fiber, so its kernel is locally free and one lifts in that kernel. Affineness gives actual extension classes on the product. One-extensions of flat families are flat. A two-extension class gives a triangle with the two prescribed cohomology sheaves, compatibly with passage to fibers.

2. In any such family of triangles
$$
               K'\longrightarrow C'\longrightarrow J'[-1]
                    \longrightarrow K'[1],
$$
containing the triangle of $C$, the inverse transform near that point is a family of ideals of $r$ distinct points tensored by line bundles of degree zero. This is an open condition. To see it locally, at a point of the original fiber the inverse perfect complex is represented either by a line in degree zero or, at a reduced point of $Z$, by a map from a line to a rank-two bundle in degrees $-1,0$ whose entries are regular parameters. These forms lift locally by cancellation of invertible differentials. In the second case the common zero scheme of the entries is étale over the base near the point by the relative Jacobian criterion. The quotient is its ideal times the determinant line by the Koszul complex. Properness of the surface lets us shrink the base to retain these descriptions everywhere and make the zero scheme finite étale of degree $r$. The determinant class is constant numerically. In particular the family maps to the unordered configuration space times $\widehat X$, and one may take an étale cover to order the points. Any previously imposed open conditions on the original configuration can be retained after shrinking.

## Semistability and isotropy

Use Gieseker semistability for the product polarization on $Y$. Take the maximal torsion subsheaf, if present, as the first piece of a filtration of each of $K,J$ and then the Harder–Narasimhan pieces of the torsion-free quotient. The resulting nonzero pieces $D_i$ vary in families on a nonempty open set of the ordered configurations and twists. Indeed first apply generic flatness to the cohomology sheaves, spread out the generic torsion subsheaves and their quotients, and shrink to preserve torsion-freeness of the quotients and lower-dimensional support of the torsion. The latter properties are geometric here. For the pure quotients use the relative filtration on the open stratum, see [Nitsure, Schematic Harder–Narasimhan Stratification](https://arxiv.org/abs/0909.0891). The canonical pieces are independent of the ordering. Hence the combined map to the parameters $\alpha(D_i)$ has image dimension at most four by (1).

Conversely vary **each piece separately** by arbitrary translations and degree-zero twists near the identity on $Y$. Each filtration can be reassembled locally around the starting data. In fact for an initial part $A$ and next quotient $B$ in the same filtration, $\operatorname{Hom}(A,B)=0$ by the strict order of the reduced Hilbert polynomials or by torsion-freeness of $B$. Therefore $\operatorname{Ext}^2(B,A)=0$ by Serre duality. Apply deformation fact 1 successively. The pieces are still the prescribed canonical ones since translations and degree-zero twists preserve the polynomials and semistability. Now lift the original two-extension between the reassembled $J'$ and $K'$ and use fact 2. Thus the dimension of the original combined image is at least the sum of the independent image dimensions in (2).

There are at least two positive-rank pieces and each nonzero piece contributes at least two. The upper bound of four forces precisely one piece for each sheaf and equality in the rank-two image alternative of (2). In other words $K,J$ are torsion-free semistable, and
$$
                   \chi(K,K)=\chi(J,J)=0.                         \tag{3}
$$

## Recovering the product numerical class

Apply (1) also to $\alpha(\Phi^{-1}K)$, which varies rationally since $K$ does on an open set. Translating all the points by $z$ replaces $\Phi^{-1}K$ by $t_{-z}^*\Phi^{-1}K$ up to isomorphism. Indeed conjugating a translation under the product transform gives a translation and a degree-zero twist, exact on sheaves by the elliptic kernel description. Thus taking $H^0$ commutes with this conjugate. The line $M$ itself is unchanged up to isomorphism by translation. Formula (2) for $y=0$ and (1) show that the first Chern matrix and the top character of $\Phi^{-1}K$ are divisible by $r$, since all the relevant homomorphisms between factors of $E^2$ are integers. No cancellation in a group of geometric torsion points is used.

We can therefore apply **The numerical obstruction** of [interpolation.md](interpolation.md) using (3), obtaining
$$
 \operatorname{ch}(\Phi^{-1}K)=(h,-rH,r(h-1)),\qquad
 H\ \text{diagonal},\quad h=uq,\quad h-1=pv,\quad r\mid pu,
$$
where $uq-pv=1$ and $p/q<\mu<u/v$. In particular **both** $K$ and $J$ now have diagonal first Chern matrices since the product transform preserves the exterior-product span and the two inverse classes differ by $(1,0,-r)$.

## A dimension bound using modules of finite length

Let $D$ be either sheaf $K,J$. Its numerical vector $(t,h_1,h_2,s)$ has $ts=h_1 h_2$, by (3) and diagonality. Thus it is $\ell$ times the exterior product of two primitive rank-degree vectors of positive ranks, where $\ell$ is the gcd of its four entries. This follows by factoring the rank-one integer matrix with rows $(t,h_2)$ and $(h_1,s)$.

Choose an elliptic equivalence for each of the two primitive vectors as in [characteristics.md](characteristics.md). Their product $\Psi$ sends skyscrapers to exterior products $U$ of the indicated stable bundles. These products are Gieseker stable in every characteristic under consideration. To verify this, realize each elliptic bundle by pushforward from a cyclic étale cover of degree its rank. Pullback on the product gives a sum of line bundles with the same numerical class. They are pairwise distinct since translation on the cover of a degree prime to the covering degree has free orbit under the deck group. The product deck group permutes the summands transitively. The sum is polystable, and every subobject of the same reduced Hilbert polynomial is a sum of a subset of its distinct stable summands. An equal-polynomial proper subsheaf downstairs would give a nontrivial invariant subset upstairs. A destabilizer is also impossible by pullback, since Euler polynomials scale by the étale degree.

Every semistable sheaf $D$ of this class is filtered by such $U$. Indeed $\chi(U,D)=0$, and if both directions of Hom vanished for every $U$, Serre duality would imply all Ext vanish, contradicting that skyscrapers form a spanning class under the equivalence. A nonzero map in either direction is an injection from $U$ or a surjection onto $U$ in the abelian category of semistable sheaves of this fixed reduced Hilbert polynomial. Induct on $\ell$. Applying $\Psi^{-1}$ now takes $D$ to an ordinary sheaf of length $\ell$, by the filtration. In particular the automorphisms and isomorphisms are exactly those of that length-$\ell$ sheaf.

Here is an explicit parameter count for all these finite-length sheaves. Stratify by $k$ distinct ordered support points with lengths $m_1,\ldots,m_k$ summing to $\ell$, and frame the underlying vector spaces at these points. The group changing frames has dimension $b=\sum m_i^2$. For fixed support and a summand of length $m$, the data are two commuting nilpotent matrices of size $m$ in local parameters. These have dimension at most $m^2-1$. In fact there are finitely many Jordan types for the first matrix, each orbit has dimension $m^2-c$ for centralizer dimension $c$, and the second matrix lies in the proper closed nilpotent locus of that centralizer, of dimension at most $c-1$. Local parameters can be fixed at the origin and translated with the support, since only the $m$-th infinitesimal neighborhood is required. Thus including the supports gives parameter dimension at most
$$
                         b+k\le b+\ell.                           \tag{4}
$$
These are actual algebraic families with frames, using the truncated local rings and the kernels of $\Psi$. In particular all further counts can be made on varieties, after finite stratification for base change.

Write $\ell_0,\ell_1$ for the two gcds for $K,J$ and $b$ now for the sum of the two frame group dimensions. We have
$$
 \operatorname{Hom}(J,K)=\operatorname{Ext}^1(J,K)=0,\qquad
                   \dim\operatorname{Ext}^2(J,K)=r.              \tag{5}
$$
For the vanishings use the cohomology-sheaf spectral sequence for $\operatorname{Ext}^*(C,C)$. The terms at $(0,-1)$ and $(1,-1)$ survive, the former in negative total degree and the latter in total degree zero. The identity already gives a nonzero permanent class at $(0,0)$, whereas $C$ is simple and has no negative self-Ext by equivalence with a rank-one ideal times a line. Simplicity also follows directly by taking double duals. The dimension in (5) follows from (3), symmetry of the Euler form and $\chi(C,C)=-2r$.

Use the two framed families from (4), restrict to (5), and adjoin the two-extension class, at a cost of $r$ parameters. These classes form vector bundles on suitable strata by base change. On affine patches one realizes their tautological classes by triangles as in deformation fact 1. Restrict to the open condition of fact 2. The image in the unordered configuration and twist space has dimension at most
$$
            b+\ell_0+\ell_1+r-(b-1)=\ell_0+\ell_1+r+1.
$$
Indeed the frame group orbit of a tuple is in the fiber and has dimension $b-1$. The stabilizer consists of automorphism pairs preserving the two-extension class. Every such pair lifts to an automorphism of its triangle by compatibility with the connecting morphism. Simplicity of the middle complex then makes the pair common scalars, and those scalars do stabilize the class. The dimension argument uses ordinary orbit dimensions and does not require separability. Equivalently one may take the natural frame action on the relative Ext bundle on the open locus (5), where it commutes with base change, and count these orbits before choosing any local representative of the triangles.

All general configurations and twists arise, of dimension $2r+2$. Hence $\ell_0+\ell_1\ge r+1$. On the other hand $\ell_0\ell_1\mid r$ by (5) and the integral Euler pairing. Since $\ell_0\ell_1+1\ge\ell_0+\ell_1$, this forces $\{\ell_0,\ell_1\}=\{1,r\}$ with multiplicities. One inverse numerical class is consequently divisible by $r$. Thus $h\equiv0$ or $1\bmod r$, giving $r\mid u$ or $r\mid p$ exactly as in [general-pairs.md](general-pairs.md).

This proves interpolation. The remaining divisor and slope arguments there work without change. In the independence argument the degree of the projection of an elliptic subgroup is the full degree, including inseparable multiplicity. Finally [boundary.md](boundary.md) passes each nonzero minor to all infinite fields of the given characteristic. For a specified finite field the rational-point issue remains separate.
