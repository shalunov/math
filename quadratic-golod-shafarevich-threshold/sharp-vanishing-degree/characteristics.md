# Positive characteristics away from the relation count

The interpolation theorem, the slope criterion and the moving-degree estimate apply over an algebraically closed extension of every prime field $\mathbb F_p$ with $p\nmid r$. Consequently each numerical upper bound from those arguments holds over **every infinite field of such a characteristic**, by the minor criterion in [boundary.md](boundary.md). In particular the 28 sharp cases in [degree-estimate.md](degree-estimate.md) have no possible exceptional primes outside the divisors of their respective $r$.

Here are details of the changes to [interpolation.md](interpolation.md). Care is needed even for $p\nmid r$ because the ranks of auxiliary sheaves can be divisible by $p$.

## The curve and the equivalences

It suffices to work over a large algebraically closed extension by the minor criterion. Take a Tate elliptic curve over the completion of an algebraic closure of $\mathbb F_p((q))$, using the parameter $q$. It is ordinary, since $q^{1/p}$ gives a point of order $p$ in the multiplicative uniformization. It has geometric endomorphism ring $\mathbb Z$ by Tate uniformization. Indeed the endomorphisms lift to analytic group homomorphisms of the multiplicative group preserving the period group and are integral powers, as is also seen from the Laurent expansion of a multiplicative function. See [Fresnel–van der Put, §5.1, Exercise 5.1.14](https://math.bu.edu/people/yangzhe/FvdP_RigidGeometryApplications.pdf#page=139). Thus the matrix description of the Néron–Severi group holds, and $E[r]$ has the required basis since $p\nmid r$.

For clarity one can obtain all needed integral transforms directly from the Poincaré equivalence, tensoring by a line bundle and shifts. See [Bhatt, Theorem 6.3.1 and §7.4](https://www.math.ias.edu/~bhatt/teaching/mat731f17/lectures.pdf#page=44). On rank-degree pairs these operations give the ordinary Euclidean algorithm. For each coprime rank and degree an equivalence carries all skyscraper sheaves bijectively to the stable bundles of these invariants. This follows also by applying the fixed-slope category equivalence with torsion sheaves and taking its simple objects. Its kernel is a vector bundle since all fibers over its parameter curve are vector bundles in degree zero, by the perfect-complex flatness criterion. The transposed kernel likewise induces an equivalence, by duality and the formula for the inverse kernel of an elliptic equivalence.

Here is a way to verify that the determinant is a degree-one parameter without assuming separability of a set-theoretic bijection. For a kernel $\mathcal U$ of this equivalence write $b$ for its rank, $a,k$ for its coordinate degrees and $\ell$ for its top Chern character. The matrix $\left(\begin{smallmatrix} a&b\\\ell&k\end{smallmatrix}\right)$ has determinant 1 by preservation of the elliptic Euler pairing, after choosing the direction with first row $(a,b)$. If $z$ is the integral mixed coefficient of $c_1(\mathcal U)$, then
$$
 \chi(\mathcal U,\mathcal U)=2b\ell-2(ak-z^2).
$$
This Euler characteristic is zero. Applying the inverse equivalence on one factor takes the kernel to the diagonal sheaf, whose self-Euler characteristic is zero. Thus $z^2=1$. The map to the determinant curve is a translation composed with multiplication by $z$ up to the sign convention for the Poincaré line, so it is an isomorphism. The behavior under translations used in the proof follows as well. Two families with isomorphic stable fibers differ by a parameter line bundle, by base change applied to the sheaf of homomorphisms and its evaluation map.

The action on product numerical classes needs no complex cohomology. It preserves the four-dimensional exterior product span and acts there by the product matrix. The mixed line is the Euler-orthogonal complement of that span, so its generator goes to itself up to sign. Semistability on translated elliptic directions follows by the isogeny splitting proof in [interpolation.md](interpolation.md). The ordinary curve admits a cyclic étale isogeny onto it of any prescribed degree. For the Tate curve this is the quotient map from the multiplicative uniformization with periods $q^{b\mathbb Z}$ to the one with periods $q^\mathbb Z$.

## Replacing the trace argument

The descent and invariant Ext calculations use exactness of finite-group invariants, valid since $p\nmid r$. In particular
$$
 \chi_Z(T,T)=\chi(T,T)/r
$$
is an even integer. It is the self-Euler pairing of the alternating sum of the descended cohomology sheaves on the quotient abelian surface, and this self-pairing is even by Riemann–Roch. Hence invariant Serre duality gives even $\operatorname{ext}^1_Z(T,T)$.

For a linearized sheaf $T$ of positive rank, suppose $\operatorname{ext}^1_Z(T,T)=0$. Vary a degree-zero line $M$ in a formal one-parameter family beginning at the identity in $\operatorname{Pic}^0(Y)$ with nonconstant generic point. Let $\mathcal N(M)$ be the tensor product of all its translates by the translation parts of the conjugated $Z$-action, with multiplicities indexed by $Z$. This norm has its natural permutation linearization for those translations. Thus $T\otimes\mathcal N(M)$ is a family linearized for the original translated-and-twisted action, since the twisting lines already occur on $T$.

The family must be formally constant. Indeed a linearized isomorphism from the constant $T$ modulo $t^j$ lifts modulo $t^{j+1}$. To see this, pull back the exact sequence of the next thickening of the family by the map from $T$ given by the previous isomorphism on constant sections. The obstruction to lifting these sections lies in $\operatorname{Ext}^1(T,T)^Z$, since the kernel is $t^j T$ and the extension is linearized. A lift can be taken invariant by exactness of invariants. Extending it linearly in the power series parameter gives an isomorphism by flatness and reduction modulo $t$. Starting with the identity constructs the compatible lifts.

But the determinant of the family varies by $M^{\otimes r\operatorname{rk}T}$ as a Picard point, since translations act trivially on degree-zero classes. Multiplication by any nonzero integer on an abelian variety is finite, even if inseparable. No nonconstant reduced formal arc can therefore map to the constant identity arc. This contradiction proves $\operatorname{ext}^1_Z(T,T)\ge2$. With the trivial group the same reasoning gives the ordinary bound for positive-rank stable factors. These are exactly the two uses of trace injectivity in the characteristic-zero argument.

The remaining spectral sequence, semistability and matrix inequalities now apply unchanged. In [elliptic.md](elliptic.md), independence of the two parameter forms also uses only finiteness and surjectivity of an isogeny, with no differential argument. This proves the stated extension.

## Scope

No obstruction is deduced in the primes dividing $r$. The particular cyclic configuration with a basis of $E[r]$ as geometric points is unavailable in those characteristics, and its argument by exact invariants also fails there. Neither issue implies any deficiency of the universal relation matrix. Likewise, a nonempty open set over an algebraic closure does not alone supply a rational point over a small finite field.
