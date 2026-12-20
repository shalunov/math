# Uniform anticoncentration for a Gaussian walk with state-dependent step sizes

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000159.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000159&version=1)

**Result.** A one-dimensional Gaussian walk started at zero puts at most $C/\sqrt{N}$ probability in $[-1,1]$ after $N$ steps, even when the volatility is any measurable function of position taking values in $[1,2]$. Constant volatility already attains this order. The new argument constructs an invariant density bounded above and below, then uses it to control smoothing in both time directions.

Let $Y_1,Y_2,\ldots$ be independent standard normal variables. Fix one Borel
function $\sigma:\mathbb R\to[1,2]$, and put
$$
X_0=0,\qquad X_{n+1}=X_n+\sigma(X_n)Y_{n+1}.
$$
There is an absolute constant $C$ such that for every integer $N\ge1$,
$$
\Pr\{|X_N|\le 1\}\le C/\sqrt N.
$$

The quantified theorem is [GaussianAnticoncentration.main](Challenge.lean).
The constant is chosen **before** the probability space, innovations, volatility
and time. The unused index-zero innovation follows the original Lean convention.
The hypothesis is about a single function of position, not arbitrary adapted
volatilities. No continuity of that function is assumed. The theorem concerns
one dimension, one starting point and one interval. It does not determine the
optimal constant.

A second-moment estimate alone does not control the mass in a fixed interval.
Nor are the increments generally independent: each scale depends on the preceding
innovations. The proof uses the transition operator instead.

## Reading the proof

[Solution.lean](Solution.lean) contains the complete argument. The principal
steps, in mathematical rather than file order, are:

1. **Transition law.** `X_indep_next` and `law_iterate` identify the update
   with a Markov kernel whose row at $x$ is Gaussian with mean $x$ and variance
   $a(x)=\sigma(x)^2$. The proof does not condition on a future sequence of scales.
2. **Stationary density.** On a circle of period $L$, first construct a stationary
   law for the wrapped walk. Starting from this law, integrate the heat kernel
   over variance time from zero to $a(x)$. For every nonzero frequency the
   integrated multiplier is a constant times $1-\exp(-c a(x))$, where $c>0$
   depends on the frequency. The difference cancels by stationarity. Thus the
   occupation measure is a multiple of Haar measure
   (`stationary_wrappedOccupation_eq`). Comparison with five Gaussian steps
   gives bounds uniform in the period. Periodic lifting and a limit yield
   `bounded_stationary_density`: an invariant measure $\rho(x)\,dx$ on the
   line with $1/1152\le\rho\le36$. This is not a stationary probability on the line.
3. **Smoothing in both directions.** Relative to that measure the transition
   and its adjoint both dominate a fixed multiple of a unit-variance Gaussian
   transition (`walk_environment`). Fourier estimates for the Gaussian,
   combined with the loss in Jensen's inequality, give a Nash recurrence
   $u_{j+1}\le u_j-c u_j^3$ for each relevant squared $L^2$ norm, with $c>0$
   uniform (`orbit_nash_recurrence`).
4. **The origin matters.** The point mass at zero is not an $L^2$ density.
   Use the actual first Gaussian step as the initial density and split the
   other $N-1$ steps between that density and the interval indicator. The two
   squared norms decay at order $j^{-1/2}$; their pairing gives the desired
   bound. See `seeded_interval_decay`, `uniform_seeded_walk` and
   `target_of_seeded_bound`.

## Sources and scope

The [question](https://mathoverflow.net/questions/476168) is due to Sudharsan
Rajendiran. The [root Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/c6612b9d43560d2c89c70af38ebc29545ad50cd0/statements/mo-476168.lean)
is reproduced with the same recursion and quantified proposition.
The [transition-law argument](https://github.com/lefttosolve2/open-math-agents/pull/255135)
and the [full proof](https://github.com/lefttosolve2/open-math-agents/pull/256469)
come from Stanislav Shalunov (@shalunov). The two analytic hypotheses of the
earlier reduction are not postulates of this project. In particular, the
proof proceeds directly to the required interval estimate, not the full
all-starts, all-intervals generalization proposed there.

The code was ported directly from [the original full proof at 3b87b04](https://github.com/shalunov/open-math-agents/blob/3b87b040000d11805adebe2d48006a5cdf1f9818/proofs/mo-476168.lean).
A [later merged copy](https://github.com/lefttosolve2/open-math-agents/blob/f8fdaea79e3ee26b05cfcb5ad505cc3c4db1f063/proofs/mo-476168.lean)
credits that original; it is not the source of this port. The new project
uses explicit statements in place of external references and exposes the
walk and the wrapped transition for Lean's module system. AI contributions,
licensing and limitations of review are described in
[formalization.yaml](formalization.yaml) and [NOTICE](NOTICE).

## Verification

Use the pinned Lean and Mathlib release `v4.35.0-rc2`:

```sh
lake exe cache get
lake build
```

The sole placeholder is deliberate and confined to the challenge. The
solution does not import the challenge. Direct checks on the earlier Lean
4.33.1 toolchain are not a substitute for the pinned Comparator and independent
kernel checks in the [official preflight workflow](https://submit.palomar-registry.org/llms.txt), using this project's `comparator.json`.
