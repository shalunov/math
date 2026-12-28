# Removing the finite exception from the constant gap

In the notation of [constant-gap.md](constant-gap.md), **for every $n\ge4$ and every infinite field $K$**,
$$
             D\le \nu_K(n)\le D+t,\qquad
          t=\begin{cases}2&n\text{ even},\\3&n\text{ odd}.\end{cases}
$$
The strengthening here is in the quantifier on $n$. We make the large-$n$ estimate effective and use [verify-gap.py](verify-gap.py) for the bounded range. The known exact cases with $n<4$ are separate.

## Counting by primitive norms

Use $m,a,\tau,L,z,j$ and the upward rounding of [constant-gap.md](constant-gap.md). For this estimate suppose $n\ge500$. We have
$$
 \theta\ge am/r,\qquad L\le4m,\qquad
 0<L-1-z(1)\le\frac{r}{m^2(m-1)}<\frac2m.
$$
The first inequality uses $\arctan x\ge x/(1+x^2)$, the second uses $a\in\{1,\sqrt3/2\}$, and the third uses the Lipschitz bound for arctangent.

The norm identity behind the phase width can be written as
$$
             (p-q\tau)(u-v\bar\tau)=j+\bar\tau .
$$
For a non-full interval let $k\ge1$. The two cases are disjoint by coprimality.
$$
\begin{array}{c|c|c|c}
      &j& \text{factorization}&\text{norm of right side}\\ \hline
 u=rU & kr &(p-q\tau)(\tau U-v)=1+k\tau & M_+=1+kn+k^2r\\
 p=rP & kr-n &(u-v\tau)(\tau P-q)=k\tau-1 &M_-=1-kn+k^2r
\end{array}
$$
For the second row divide the preceding identity by $\tau$ and conjugate. In each row the element being factored is primitive in the Gaussian or Eisenstein ring since $1,\tau$ form an integral basis and its coordinates are relatively prime. A rational prime cannot divide it in the ring. Consequently inert primes do not divide its norm, a ramified prime occurs in the norm at most to the first power, and only one of the two conjugate factors of each split prime may occur. By unique factorization it has $d(M_\pm)$ divisors up to units, where $d$ is the ordinary divisor count. The first factor must have negative imaginary part, allowing at most $t$ associates. That factor determines the second and all four integers. Hence the respective counts are at most $t d(M_\pm)$.

Each such interval has phase width at most
$$
           \frac{a}{(m+j)\theta}\le \frac{1}{m(k\pm m/r)},
$$
where the upper sign is for $u=rU$. For any positive integer $b$ define
$$
 C_b=\frac3m+\frac{t}{m}\sum_{k=1}^b
       \left(\frac{d(M_+)}{k+m/r}+\frac{d(M_-)}{k-m/r}\right)
                 +\frac{4m+4}{m(b+1-m/r)}.                      \tag{1}
$$
If $C_b<1$ then the claimed upper bound follows. Indeed consider any initial segment of $s$ chosen slopes. All perturbations, including the initial one, can be made to have total loss less than $1/m$ by using a geometric series, and the cutoff costs less than $2/m$. Full intervals cost at most $t-1$ altogether. The remaining intervals with $k\le b$ are counted in (1), and each step for $k>b$ costs at most $c=1/(m(b+1-m/r))$. Thus
$$
          s\ \le\ z(x_s)+t-1+C_b+c(s-4m-4)
                 < L+t-1+c(s-4m-4).
$$
Since $c<1$ and $L+t-1<4m+4$, necessarily $s<4m+4$. The process therefore ends, with $s<L+t-1$ at the final slope. The degree $s+1<L+t$ is at most $D+t$.

## A cutoff of 40000

For the primitive norms here we have
$$
                         d(M)\le\tfrac52 M^{1/4}.
$$
To verify it, maximize $(h+1)^4/\ell^h$ separately for each prime power $\ell^h$. Primes $\ell\ge16$ contribute at most one. For the Gaussian norms only $2,5,13$ remain, with maximizing exponents $1,2,1$ including the ramification restriction. The product of their ratios is $(16/2)(81/25)(16/13)<32$. For Eisenstein norms the remaining primes are $3,7,13$ with exponents $1,1,1$, and the product is still smaller. Use $32<(5/2)^4$.

For $m\ge20000$ take $b=10$. Then $M_\pm\le k^2(m+2)^2$, $m/r<1/m$, and $\sum_{k=1}^{10}k^{-1/2}\le2\sqrt{10}-1$. It follows that
$$
       C_{10}\le\frac3m+
       \frac{15\sqrt{m+2}}{m-1}(2\sqrt{10}-1)
             +\frac{4m+4}{11m-1}<1.
$$
All terms decrease with $m$, and the last strict inequality holds at $m=20000$.

## Bounded verification

Run `python3 verify-gap.py` in this directory. It uses no floating-point operations. For $500\le n<40000$ it verifies (1) for some $1\le b\le10$ by trial division at the eligible primes up to the square root of the norm. These primes are $2$ or $1\bmod4$ in the Gaussian case, $3$ or $1\bmod3$ in the Eisenstein case. The square roots here are below $200020$.

For $4\le n<500$ the script checks the actual rational sequences with [general-slopes.py](general-slopes.py). It sometimes rounds up further to keep denominators small and to avoid intermediate gcds. Every resulting term is checked against the original criterion, and the degree is compared to $D$ obtained from the exact recurrence. Thus no accuracy assumption on this extra rounding is involved.
