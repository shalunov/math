# Endpoint slopes and generic dimensions in the common elliptic family

The [vanishing theorem](chain-monodromy.md) tracks a largest slope. Here we keep the entire multiset. This computes how many dimensions have to be removed at the target degree, including when the vanishing theorem misses the target. The result is for the common elliptic family, with no claim of minimal dimensions among unrestricted presentations.

Fix $n\ge4$, $r=\lfloor n^2/4\rfloor+1$ and $f(x)=n-r/x$. In arbitrary characteristic take general parameters of [general-pairs.md](general-pairs.md), using the [characteristic-free interpolation proof](general-characteristics.md). The numerical rule below uses ordinary integers in every characteristic. A multiset entry $a/b$ is in lowest terms with $b>0$. It records **one stable constituent of rank $b$ and degree $a$**, counting multiplicity in the semistable quotients of the Harder–Narasimhan filtration. All bundles here are on a smooth elliptic curve over an algebraically closed field.

## Recursion

Start $S_1=\{n\}$. For each copy of $x=a/b$ in $S_i$ contribute the following entries to $S_{i+1}$.

* For $x\le0$ contribute nothing. For $0<x\le1$ contribute $a$ copies of $n-r$.
* If $1<x\le n$ is admissible as in [general-pairs.md](general-pairs.md), contribute $\gcd(a,r)$ copies of $f(x)$.
* Otherwise take the maximal forbidden Farey interval containing $x$, with endpoints $l/k<u/v$ and $uk-lv=1$. Let $g=\gcd(l,r)$ and $e=r/g$. Contribute
$$
   e(ak-bl)\ \text{copies of } f(u/v),\qquad
   g(bu-av)\ \text{copies of } f(l/k).
$$

**Theorem.** These are the generic endpoint spectra through the vanishing degree. In particular the ordinary Hilbert dimensions in this family are
$$
        h_0=1,\qquad h_i=\sum_{a/b\in S_i}\max(a,0)\quad(i\ge1).        \tag{1}
$$
For $i\ge2$ the defect in the last-relation exact sequence is
$$
 h_i-nh_{i-1}+rh_{i-2}
 =\sum_{a/b\in S_i}\max(-a,0)
  +r\sum_{a/b\in S_{i-1}}\big(b-\max(0,\min(a,b))\big).             \tag{2}
$$

## Proof

Use the actual recursion $F_1=L$, $F_{i+1}=L\otimes t_v^*G(F_i)$ of [elliptic.md](elliptic.md), with general point pairs $(P_j,Q_j)$ and disjoint evaluation lists after translation. Recall that $H^0(F_i)$ identifies with $A_i^*$. Work first at the geometric generic parameters $w,v$ of the line and the translation over the constant field of the curve and the pairs.

On an elliptic curve a Harder–Narasimhan filtration splits, since the extensions in question are dual to maps from larger slopes to smaller ones. The functor $G$ commutes with direct sums. On each semistable piece of slope $x>1$ it is exact on the filtration by stable constituents. Indeed all the evaluations at individual points are surjective by $H^1(F(-P_j))=0$, and sections are exact on the filtration. Apply the kernel lemma to the two resulting exact rows, using that the target skyscrapers have distinct support. At admissible $x$ the interpolation argument in [elliptic.md](elliptic.md) gives a semistable output of slope $-r/x$ for each nonexceptional stable constituent. Such outputs for the same input slope are again semistable in extensions. Their common rank per original constituent is $a$, so the multiplicity of stable factors of rank $a/\gcd(a,r)$ is $\gcd(a,r)$. In a forbidden interval use (2) of [interval-resolution.md](interval-resolution.md) directly on the **whole** semistable piece. This is important because there the two output slopes are distinct. Riemann–Roch gives exactly the two multiplicities above, and the stable classes before the final twist belong to constant lists.

For $0<x<1$ each individual evaluation of sections is injective by semistability of the negative twist. At $x=1$ it is an isomorphism provided no stable constituent is the degree-one line of the point, since the stable factors are lines. In either case $G$ is the section space tensored by $\mathcal O(-\sum_j Q_j)$. For negative slopes there are no sections, and for zero slope the same holds when no stable constituent is trivial. These assertions give the two remaining rules subject to avoidance of the exceptional classes.

Here are details of simultaneous avoidance. Only finitely many steps are needed, by the vanishing theorem or by the decreasing phase bound expressed in slope coordinates in [constant-gap.md](constant-gap.md). In the formal recursion the maximum positive slope follows the upper rounding there, with the raw slope recorded before the next rounding. In particular no later branch outlasts this one. It suffices to take the paired interpolation, interval resolutions and [determinant curves](determinant-curves.md) for finitely many slopes over the constant field. For each output before twisting that is nonconstant, its ancestry is through an admissible input with intermediate gcd and the equality step $x\mapsto f(x)$. The other possibilities give only constant classes before twisting. Along any consecutive such string the input slopes decrease strictly since $x^2-nx+r>0$. The input to the string is either $F_1$ or a stable class constant before twisting. In particular the first determinant form uses $\lambda_0=0$ or $\lambda_0=x_1-n$ if the first input of this string has slope $x_1$. Every subsequent form uses $\lambda_i=-r/x_i=x_{i+1}-n$. These slopes are distinct, including the initial one. A first constant determinant after twisting would give precisely the impossible chain (1) of [chain-monodromy.md](chain-monodromy.md). Constant outputs before twisting alone cannot give this failure since the line parameter occurs with positive rank. All constituents after twisting consequently avoid the prescribed finite lists, including the cases of slopes one and zero. This argument works for every branch whether it comes from a top or a lower slope.

This proves the spectrum assertion and (1) by Riemann–Roch. In particular the computation is made on the geometric generic fiber. The dimensions in (1) are dimensions of kernels of matrices on the original spaces, hence hold on a common nonempty open. One can also spread out the finite filtrations and decompositions from a finite extension of the function field and shrink to where their factors are stable. For (2), $\operatorname{rk} F_i=h_{i-1}$ and the degree of $F_i$ is $nh_{i-1}$ minus $r$ times the rank of one evaluation at the preceding step. That rank is the sum of $\max(0,\min(a,b))$ over $S_{i-1}$ by the preceding argument. Adding the negative-degree correction in (1) proves (2).

For implementation, $x\mapsto r/x$ exchanges maximal forbidden intervals with maximal forbidden intervals. Indeed on an endpoint pair the product of the two cancellations in reducing the images is $r$, so the determinant stays one in absolute value and the new numerator divisibilities are again of the required type. The map is an involution. Thus given the least admissible upper bound $U(x)$ the lower endpoint in the last rule is $r/U(r/x)$.

## Sizes of the residual spaces

The calculation [endpoint-spectrum.py](endpoint-spectrum.py) checks both the rank and degree update and compares the vanishing index with the upper rounding. For example running it with arguments 7 and 8 and the flag `--verbose` gives the following exact data.

| $n$ | $D$ | first $i$ with positive defect | $h_D$ | $h_{D+1}$ | $D_E$ |
|---:|---:|---:|---:|---:|---:|
| 7 | 12 | 12 | 1325025 | 570375 | 14 |
| 8 | 12 | 12 | 4165425 | 0 | 13 |

For $n=6$ one instead has $D=D_E=9$ but already a positive defect of 144 in degree 8. This illustrates why the vanishing target is weaker than the full series. The separate seven-generator binary construction is outside this elliptic family.
