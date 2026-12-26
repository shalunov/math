# Finite-order corrections to the quantum random-energy limit

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50508214852/job/155846516378)

The quantum random-energy model describes the leading pressure of a quantum $p$-spin glass as the interaction order $p$ goes to infinity. **How far off is that prediction at large but finite $p$?** The [paper](paper/FiniteOrder.pdf) proves the three predicted $1/p$ corrections and computes the $1/p^2$ correction in the quantum regime. The [Lean proof](src/Pass6StrictThermalPressure.lean) checks the main theorem starting from the finite-spin Hamiltonian.

[Paper (PDF)](paper/FiniteOrder.pdf) · [TeX](paper/FiniteOrder.tex) · [Lean source](src/)

## What is new

The leading limit was already known. [Kouraich, Manai and Warzel (2025), Remark 2 and Eq. (1.11)](https://arxiv.org/html/2505.02458v1#S1.SS2) explicitly asked for a proof of the three predicted $1/p$ corrections. This paper proves all three, gives an explicit quantum $1/p^2$ term with a spin-flip variance contribution, and proves fixed-order volume existence for all sufficiently large odd $p$ in the strict quantum and unfrozen regimes.

## What the theorem says

The model is a Gaussian $p$-spin glass in a transverse field $\Gamma$. For spin configurations with overlap $R$, the Gaussian energies have covariance $NR^p/2$. The pressure is $N^{-1}\mathbb{E}\log(2^{-N}\operatorname{Tr}e^{-\beta H})$. First take $N\to\infty$ at fixed integer $p\ge 2$, using lower and upper limits where needed. Then take $p\to\infty$ at fixed $\beta,\Gamma>0$.

Write $a=\sqrt{\log 2}$, $b=\beta\Gamma$, $\kappa=\Gamma\tanh b$, and $f=\log\cosh b$. The classical random-energy pressure $P$ is $\beta^2/4$ for $\beta\le 2a$ and $\beta a-\log 2$ for $\beta>2a$.

| Regime | Leading pressure | $1/p$ coefficient | $1/p^2$ coefficient |
| --- | --- | --- | --- |
| Quantum: $f>P$ | $f$ | $\beta/(4\kappa)$ | $\frac{\beta(\Gamma^2-\kappa^2)}{4\kappa^3}+\frac{b\tanh b+b^2/\cosh^2 b}{32\kappa^4}$ |
| Classical, unfrozen: $f<P$, $\beta<2a$ | $\beta^2/4$ | $\Gamma^2$ | Not asserted |
| Classical, frozen: $f<P$, $\beta>2a$ | $\beta a-\log 2$ | $\beta\Gamma^2/(2a)$ | Not asserted |

The remainders are $o(p^{-2})$ in the quantum regime and $o(p^{-1})$ in the two classical regimes. These expansions hold for both parities and for both volume envelopes. The fixed-$p$ volume limit exists at every even order and at all sufficiently large odd orders in the strict quantum and unfrozen regimes. No fixed-odd-order volume limit is asserted in the frozen regime. The expansions exclude coexistence ($f=P$) and the classical freezing boundary ($f<P$ and $\beta=2a$). The limits are taken in order, not jointly.

## Verification

[`Paper3.Pass6.strictThermalPressure`](src/Pass6StrictThermalPressure.lean) proves `Paper3.StrictThermalPressure`, the main theorem under the article’s normalization. A separate checked comparison transfers the volume envelopes to the Hamiltonian with distinct interaction indices. The theorem passed an independent Lean kernel replay with only `propext`, `Classical.choice`, and `Quot.sound`. The formal proof verifies the theorem; it need not follow every line of the paper.

The original independent replay used [the Lean 4.33.1 release](https://github.com/shalunov/math/tree/bdbb6eed9c83b73170312c4f8ba1fbec0926cef0/quantum-p-spin-corrections). This compatibility snapshot pins Lean 4.35.0 for Palomar preflight and updates module headers and Lean API calls. The theorem, mathematical proof, and paper are unchanged. The [hosted Palomar preflight](https://github.com/shalunov/math/actions/runs/50508214852) passed on Lean 4.35.0 at commit `30d016d`. This is mechanical preflight, not registry registration.

From this directory, with elan installed:

```sh
lake exe cache get
bash scripts/replay.sh
lake comparator --config comparator.json
```

The compatibility snapshot pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The challenge contains the expected statement placeholder; the solution imports only the completed proof and is checked separately.

### Replay versions

For the current port, start with a fresh project build directory. The script checks
the compiler, manifest, dependency checkouts and all 373 sources, runs the default
Lake build, audits both theorem axiom lists and invokes stock `leanchecker` on
`Pass6StrictThermalPressure` and `Solution`. This local replay is separate from
the hosted preflight and from registration.

The original [source ledger](src/SHA256SUMS) matches the intermediate port
`ef787a9fdc0de07ccf5637765fb9474c59d73288`. [SOURCE-PORT.tsv](SOURCE-PORT.tsv)
maps the 371 original files to that port. The two comparison modules were
added for the port. [CURRENT-PORT.tsv](CURRENT-PORT.tsv) records the 45
subsequent changes in `d79e50a7cfd1671ea7eeebbf2d8eafd3f58358c3`.
These include explicit arguments to measurable compositions, updated
inequalities, measurability proofs and imports. Seventeen definitions moved
from Classical, Model and Target into Gaussian, including
`Paper3.StrictThermalPressure`. Their defining text is unchanged.
The source ledger and this overlay together specify the current build.

For historical Lean 4.33.1 replay, extract the exact release from a clone
containing its history. Run these commands from this project directory
with elan installed. The release includes its own toolchain, manifest,
source checksums and original replay options.

```sh
set -eo pipefail
release=$(mktemp -d)
git -C .. archive bdbb6eed9c83b73170312c4f8ba1fbec0926cef0:quantum-p-spin-corrections | tar -x -C "$release"
(
  cd "$release"
  (cd src && sha256sum -c SHA256SUMS)
  lake exe cache get
  bash scripts/replay.sh
)
```

## Attribution

The predictions go back to [Dobrosavljević and Thirumalai (1990)](https://doi.org/10.1088/0305-4470/23/15/013); see also [De Cesare et al. (1996)](https://doi.org/10.1088/0305-4470/29/8/009). [Kouraich, Manai and Warzel (2025)](https://arxiv.org/html/2505.02458v1#S1.SS2) proved the leading limit in Theorem 1.2 and listed all three predicted first-order corrections in Remark 2, Eq. (1.11). The variance in their all-index convention is $N$, rather than $N/2$; converting parameters gives the coefficients above. The paper makes no priority claim for the quantum second-order coefficient.

**AI assistance:** AI tools assisted proof development, exposition, and Lean formalization. Verification is by the Lean kernel.
