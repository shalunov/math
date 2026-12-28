# Changing the identification of the two embeddings

The rounded lower bound for a common elliptic model motivates varying the identification between the two copies of the section space. This file gives a sufficient rank criterion in even length. It does **not** assert its injectivity in general.

## A local test in one tensor position

Write $H=H^0(E,L)$ and $x_i,y_i\in H^*$ for the two evaluations of each pair, using distinct points within and between the two lists. Multiplying a functional by a nonzero scalar has no effect. For $S\in\operatorname{GL}(H)$ impose the same relations $(x_i S)\otimes y_i$ at every bond. Fix a length $2j$ and write $W_a(S)$ for the dual of degree $a$. Inside $H^{\otimes j}$ set
$$
       P(S)=W_j(S),\qquad Q(S)=S^{\otimes j}W_j(S).
$$
The second space is the corresponding space for $x_i\otimes(y_i S^{-1})$. Use the same convention $P_-,Q_-$ at length $j-1$. For a functional $b$, let $p_b$ contract the last coordinate of $P$ and $q_b$ the first coordinate of $Q$. These land in $P_-$ and $Q_-$ respectively. Put
$$
       M(S)=\bigoplus_i p_{x_iS}\otimes q_{y_i S^{-1}},\qquad
       B(S)=\bigoplus_i p_{x_i}\otimes q_{y_i}.
$$
Both maps have source $P(S)\otimes Q(S)$ and target $\bigoplus_i P_-(S)\otimes Q_-(S)$. The first detects **all** length-$2j$ equations since each half already satisfies its internal constraints. The change of coordinates on the right half is invertible.

Suppose the four spaces have constant dimensions near $S=1$, and $B(S)$ has constant rank there. Let $\mathcal K=\ker B(1)$ and $\mathcal J=\operatorname{coker} B(1)$. A sufficient criterion for $A_{2j}=0$ for general $S$ is injectivity, for one $T\in\operatorname{End}(H)$, of
$$
  \mathcal D_T:\mathcal K\longrightarrow\mathcal J,\qquad
  \mathcal D_T=
    \left[\bigoplus_i
       (p_{x_iT}\otimes q_{y_i}-p_{x_i}\otimes q_{y_iT})\right] . \tag{1}
$$
All contractions here are on the **original** spaces. Indeed take $S=1+tT$. In local bases put $B(S)$ into constant rank normal form by invertible row and column operations regular at zero. Since $M(S)-B(S)$ vanishes at zero, its first derivative in the bottom-right block is exactly (1). Derivatives of the internal bases and of the normalizing transformations disappear. Taking an invertible minor of that derivative and adjoining the pivots of $B(1)$ gives a full-column-rank minor of $M(S)$ whose leading coefficient is nonzero. This proves the criterion in any characteristic, over an infinite extension if necessary.

## The size of the reduced map for an even central obstruction

Take $n=2m$, $r=m^2+1$ and $D=2j$. Use general point pairs and denote the two endpoint bundles of $P(1),Q(1)$ by $F,G$, the latter formed by the reversed recursion. The [interval resolution](interval-resolution.md) for $(m,r/m)$ takes the form
$$
 0\longrightarrow U^\vee\boxtimes V^\vee\longrightarrow
       \bigoplus_{\ell=1}^r P_\ell^\vee\boxtimes Q_\ell^\vee
       \xrightarrow{(s_\ell)} I_Z\longrightarrow0,                \tag{2}
$$
where $P_\ell,Q_\ell$ are lines of degree $m$, and $U,V$ are stable of rank $m$ and degree $r$.

Here are sufficient hypotheses that can be checked on the **undeformed** spaces.

* Through length $j$ the dimensions are $c_i$ and each contraction at the relevant next point in either recursion is surjective onto the previous space.
* For $F$ all groups $H^1(F\otimes P_\ell^\vee)$ and $H^0(F\otimes U^\vee)$ vanish, and likewise for $G$ with $Q_\ell,V$. For example this holds if all slopes lie strictly between $m$ and $r/m$.

The first hypothesis is open by the ordinary lower bounds and openness of full rank. The endpoint bundles still exist near the identity. For $P(S)$ modify the trivial previous space at each point $y_i$ by the contraction $x_i S$ and tensor by $L$. This still computes sections exactly since the second entry is an ordinary evaluation. For $Q(S)$ use the reversed procedure at the $x_i$. Surjectivity makes these actual families of bundles of rank $b=c_{j-1}$ and degree $a=c_j$. Evaluation for $B(S)$ is then ordinary paired evaluation of the two bundles, with the indicated target since the two point lists are disjoint. The second hypothesis persists by semicontinuity. Tensor (2) by the exterior product of the endpoint bundles and take cohomology. The two hypotheses imply the constant-rank assumption on $B(S)$, with
$$
\begin{aligned}
 \mathcal K&=\bigoplus_{\ell=1}^r
       H^0(F\otimes P_\ell^\vee)\otimes H^0(G\otimes Q_\ell^\vee),\\
 \mathcal J&=H^1(F\otimes U^\vee)\otimes H^1(G\otimes V^\vee).
\end{aligned}                                                    \tag{3}
$$
For the cokernel one uses $H^1(F)=H^1(G)=0$, since the degree and the number of sections both equal $a$. The inclusion of the $\ell$-th kernel summand is multiplication by $s_\ell$. Consequently with $A=a-mb$ and $B=rb-ma$ the reduced dimensions are $rA^2$ and $B^2$. Their difference is $a^2-rb^2=c_{2j}<0$. These size inequalities alone do not certify any rank.

## Tensor structure of the derivative

On the $\ell$-th summand of (3), the map (1) has form
$$
         M_\ell^F(T)\otimes N_\ell^G-N_\ell^F\otimes M_\ell^G(T)   \tag{4}
$$
with matrices of size $B\times A$. Here are details explaining both the factorization and its limitations.

Identify the dual of $\mathcal J$ by Serre duality with $\operatorname{Hom}(F,U)\otimes\operatorname{Hom}(G,V)$, using a nonzero invariant differential. At a pair $(z_i,w_i)$ the projection from the corresponding target summand to $\mathcal J$, paired with $\alpha\otimes\beta$ in this dual, is
$$
        f\otimes g\longmapsto
          \kappa_i\big(\alpha(z_i)f,\beta(w_i)g\big) .            \tag{5}
$$
The bilinear form $\kappa_i$ is independent of $F,G,\alpha,\beta$. Indeed the projection is the twofold cohomology boundary for (2) followed by the inclusion $I_Z\to\mathcal O_X$, i.e. the boundary of the spliced exact sequence ending in $\mathcal O_Z$. Naturality for the morphism $\alpha\boxtimes\beta$ reduces it to the case $F=U,G=V$ followed by the two traces. This also defines $\kappa_i$ without a choice of local resolutions.

Fix a nonzero $u_\ell:P_\ell\to U$ and $v_\ell:Q_\ell\to V$. Each Hom is one-dimensional by stability and Riemann–Roch. Define $N_\ell^F$ by
$$
                \alpha f=N_\ell^F(f)(\alpha)\,u_\ell
$$
for $f:P_\ell\to F$ and $\alpha:F\to U$, and similarly for $G$. In the first term of (1) applied to $s_\ell(f\boxtimes g)$ the ordinary right evaluation followed by $\beta(w_i)$ contributes precisely the scalar $N_\ell^G(g)(\beta)$ times $v_\ell(w_i)$. All remaining factors, summed over $i$, define $M_\ell^F(T)(f)(\alpha)$ via (5). Exchanging sides proves (4). In particular both terms must be retained in a homogeneous deformation.

There is a useful elliptic interpretation of $N_\ell^F$. Transform by the universal family of the lines $P^\vee$ of degree $-m$. Under the strict slope hypothesis the transforms of $F$ and $U$ are bundles of ranks $A$ and $1$. The morphisms $\alpha$ become sections of the Hom bundle between these transforms. This bundle has rank $A$ and degree $B$ by the Euler pairing, and $N_\ell^F$ is transpose evaluation at the parameter $P_\ell$. The identical interpretation holds on the right. The other factors $M_\ell^F,M_\ell^G$ still involve the earlier contraction spaces. No independence or genericity of these matrices is assumed here.
