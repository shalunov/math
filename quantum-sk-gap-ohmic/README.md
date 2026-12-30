# A hard gap and critical Ohmic response in the transverse-field SK model

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50597814178/job/156125803609)

In 1993, [Jonathan Miller and David A. Huse](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.70.3147) predicted that the local longitudinal spin autocorrelation in imaginary time of the quantum Sherrington–Kirkpatrick model decays as $t^{-2}$ at its zero-temperature critical field. This paper derives that law from the original Gaussian many-spin Hamiltonian. It shows that the same local spectrum has a hard gap at every strictly higher field, and that the coefficient of the critical time decay also fixes the low-frequency spectral weight.

[Paper (PDF)](paper/SK-Gap-Ohmic.pdf) · [TeX](paper/SK-Gap-Ohmic.tex) · [Theorem map](THEOREMS.md) · [Lean source](src/SKOriginalArticle21.lean) · [Native source and verification notes](NATIVE-SOURCE.md)

**Lean status:** All 1,753 project modules build from source on stock Lean 4.35.0 with pinned Mathlib. The exact headline theorem passed, as did the standalone Comparator and an independent `con-ron` kernel replay. The hosted Palomar preflight passed on Lean 4.35.0.

## Model and order of limits

The Hamiltonian is

$$
H_{n,J}=-n^{-1/2}\sum_{1\le i<j\le n}J_{ij}Z_iZ_j-\Gamma\sum_{i=1}^{n}X_i ,
$$

where the $J_{ij}$ are independent standard Gaussian bonds, $X_i$ and $Z_i$ are Pauli matrices, and there is no longitudinal field. The observable is the site average of the longitudinal $Z_i$ Gibbs spectral measure in a single disorder sample, folded to nonnegative frequencies. It includes any weight at frequency zero.

For each **fixed** $\Gamma\ge\Gamma_*$ and each finite $\beta>0$, first let $n\to\infty$. The sample measure converges weakly **in disorder probability** to a deterministic measure $\mu_{\Gamma,\beta}$. Only then let $\beta\to\infty$ to obtain $\mu_\Gamma$. Low-frequency and long-imaginary-time limits are taken after that. None of these is a joint volume/temperature limit.

## What the theorem says

There is a field $1<\Gamma_*<2$. For every $\Gamma\ge\Gamma_*$, the cold measure has a density between $0$ and $1/\pi$ almost everywhere, hence no elastic atom at zero.

| Field | Cold local response |
| --- | --- |
| **Above $\Gamma_*$** | The support of $\mu_\Gamma$ is contained in $[g_\Gamma,\infty)$ for some $g_\Gamma>0$. This is a gap in the local spin spectrum, not a claim about the full many-body spectrum. |
| **At $\Gamma_*$** | The static response is $S_*(0)=1$. One coefficient $v_*>0$ gives $\mu_*((0,\omega])\sim v_*\omega^2/(2\pi)$ and $C_*(t)\sim v_*/(\pi t^2)$. For every finite $M$, $\rho_*(\epsilon x)/\epsilon\to v_*x/\pi$ in $L^1([0,M])$. |
| **Just below $\Gamma_*$** | Every convergent cold subsequence of the specified physical diagonal phases has positive spectral mass at zero. This does not assert existence or uniqueness of such a cold limit. |

Here $C_\Gamma(t)=\int e^{-\omega|t|}\,d\mu_\Gamma$ and $S_\Gamma(z)=\int 2\omega/(\omega^2+z)\,d\mu_\Gamma$. At criticality, $1-S_*(s^2)\sim v_*s$ as $s\downarrow0$. With $\Pi_*=S_* /(1+S_*^2)$ and $\widehat P_*(s)=\Pi_*(s^2)$, the same coefficient satisfies $v_*^2=2\int t^2\,P_*(dt)$. The density result is local $L^1$, not a pointwise density asymptotic.

## Why the result matters and what it does not say

Miller and Huse predicted the inverse-square critical spin autocorrelation in 1993. The contribution here is the derivation for the local Gibbs spectral measure of the original finite Gaussian many-spin Hamiltonian, followed by the thermodynamic and zero-temperature limits in that order. A result for an effective one-spin equation alone would not establish that the original Hamiltonian has this law. The theorem identifies the limiting measure, proves its high-field local gap, and determines the same positive coefficient in the critical imaginary-time decay and low-frequency spectral laws.

This addresses a dynamical question about a local observable, not a formula for the free energy. [Adhikari and Brennecke](https://arxiv.org/abs/1912.13041) treated the thermodynamic free energy. [Manai and Warzel](https://arxiv.org/abs/2403.06155v1) proved the corrected Parisi formula and differentiability used in the paper’s pressure-contact argument (Theorem 2.3 and Corollary 2.4 in that version); these are inputs to the identification of the physical response, not the critical spectral law itself. [Leschke, Manai, Ruder and Warzel](https://doi.org/10.1103/PhysRevLett.127.207204) established spin-glass order at sufficiently low temperature and transverse field. [The 2024 continuous-time Monte Carlo study](https://doi.org/10.1103/PhysRevB.109.024431) addresses the same model by a numerical replica calculation. [Andreanov and Mueller (2012)](https://arxiv.org/abs/1204.4156v2) studied Ohmic spectra within the glass phase. In 2026, [Manai and Warzel’s phase-boundary paper](https://arxiv.org/html/2605.19800v2#S2.SS2) determined the boundary of the self-overlap-corrected model, which they distinguish from the original SK model; their [correlation-inequality paper](https://arxiv.org/html/2608.23177v1#S2.SS1) established absence of replica order at sufficiently large field for the original model. A replica-overlap bound does not give the local spectral measure, the hard-gap/Ohmic distinction, or the endpoint coefficient. These comparisons locate the contribution without making an exhaustive priority claim.

The gap is not a many-body energy gap. The critical time variable is imaginary time; the density convergence is local in the L¹ norm, not pointwise. The below-threshold clause applies only to weak cold accumulations of the specified unmarked physical diagonal phases. It does not assert that all low-field samples have a common limit, that such a cold accumulation exists or is unique, or that the nonlinear susceptibility has Miller and Huse’s predicted divergence.

## Lean verification

The final declaration is `SK.gap_ohmic_dichotomy` in module `SKOriginalArticle21`. The strict native rebuild compiled 1,274 updated modules against locked predecessor artifacts. A separate stock Lean 4.33.1 process recursively traversed the theorem type and all proof bodies, then checked the resulting closure in an initially empty kernel. It accepted 87,253 reachable declarations and reported only `propext`, `Classical.choice`, and `Quot.sound`. The pinned Mathlib revision was `0df444a360eaa60ab8c11dca51a86af692955474`. See [the verification record](verification.json).

The [immutable Lean 4.33.1 snapshot](https://github.com/shalunov/math/tree/4ae97de0c43d47eaa4afa181d03192607da9b011/quantum-sk-gap-ohmic) is preserved separately. Its locked build rebuilt 1,274 of 1,753 modules and carried 479 existing objects. The current Lean 4.35.0 build compiled all 1,753 project modules from source; only pinned Mathlib dependencies were cached. The headline theorem’s type and proof text were preserved.

With the stock toolchain pinned by `lean-toolchain`, run from this directory:

```sh
lake exe cache get $(cat LEAN-4.35-MATHLIB-ROOTS.txt)
lake exe cache get Mathlib
lake build NativeHeadline
lake build Solution
```

`NativeHeadline` checks the original-model theorem `SK.gap_ohmic_dichotomy` and prints its axioms. The [standalone Challenge](entrypoints/Challenge.lean) imports only Mathlib; its intentional placeholder is not imported by the [Solution](entrypoints/Solution.lean). The [Comparator configuration](comparator.json) names `SK.Palomar.gap_ohmic_dichotomy`. The local comparison passed the stock Lean kernel and the independent `con-ron` replay accepted 87,007 declarations; advisory NanoDa also passed. See the [4.35.0 verification record](lean-4.35-verification.json) and [source hashes](LEAN-4.35-SOURCES.tsv). The [hosted Palomar preflight](https://github.com/shalunov/math/actions/runs/50597814178) also passed at commit `5a3b1b78eb7eaa9a3373a4e4e86ae258e1ffd95c`; con-ron accepted 87,007 declarations. This is mechanical preflight, not registry registration. The `official_hosted_preflight: not_run` field in the 4.35.0 verification record describes the earlier local run, before the separate hosted run. A few draft-stage comments in the standalone entrypoints still describe them as uncompiled; the successful current Comparator and hosted records supersede those comments. The verified source blobs have been preserved unchanged.

**AI assistance:** OpenAI models assisted mathematical argument development, exposition, and Lean formalization. See [NOTICE](NOTICE).
