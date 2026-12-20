# Borel graph tests for Markov kernels on countable sections

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000012.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000012&version=1)

**Result.** For a relation with countable vertical sections, testing against individual Borel functions is enough to guarantee measurability against every Borel Markov kernel. The new proof covers the point masses of a kernel by countably many Borel graphs; any points left in a countable section contribute zero mass.

Let $A \subseteq \mathbb R^2$ have countable vertical sections
$A_x=\{y:(x,y)\in A\}$. No joint measurability of $A$ is assumed.
The following are equivalent:

1. For every Borel function $g:\mathbb R\to\mathbb R$, the set
   $\{x:g(x)\in A_x\}$ is Borel.
2. For every Borel Markov kernel $\kappa$ from the real line to itself,
   $x\mapsto \kappa(x,A_x)$ is Borel measurable.

All real lines carry the Borel sigma-algebra. A kernel assigns a probability
measure to each input, measurably on each fixed Borel set. Here the set being
measured varies with the input. The point of the theorem is that deterministic
kernels suffice, even when no jointly Borel description of the family is given.

**Scope.** The advertised theorem is
`CountableSections.graph_iff_kernel_of_countable` in [Challenge.lean](Challenge.lean).
It neither derives joint Borelness from these tests nor resolves
[Ali Khezeli's question](https://mathoverflow.net/questions/491880) for arbitrary
Borel sections. It requires no continuum hypothesis.

## Proof

The reverse implication uses the kernel $x\mapsto\delta_{g(x)}$.
Each section is Borel because it is countable. The section mass for this
kernel is exactly the indicator of the graph test set.

For the forward implication, fix a kernel and write
$F_x(q)=\kappa(x,(-\infty,q])$. For a natural number $m$ and a rational $p$,
take the infimum over rational $q$ of
$\max(-m,q)$ when $F_x(q)\ge p$, and $m$ otherwise. This defines a Borel
function of $x$ by a countable infimum. If $y$ is a point of positive mass,
take $m>|y|$ and $p$ strictly between the left and right values at the jump.
No term in the infimum falls below $y$, and rational $q$ approaching $y$
from above give equality in the limit. Thus countably many Borel functions
cover all points of positive mass, simultaneously at every input.

Restrict each graph to the inputs where it hits $A$. By the graph test these
are Borel domains, so their union gives a jointly Borel subset $B\subseteq A$.
For **each** $x$, the discarded section $A_x\setminus B_x$ is countable
and consists of zero-mass points. Hence its mass is zero and the section
mass of $A$ equals that of $B$, which is measurable by the standard kernel
integration theorem. This is where countability matters: removing all atoms
does not rule out diffuse mass on an uncountable section. The representative
$B$ may depend on the kernel.

## Provenance and checks

[Solution.lean](Solution.lean) adapts the [first four lemmas](https://github.com/lefttosolve2/open-math-agents/blob/e2c9a369d883eecf69d5d9a4c0907d54d692ae1f/reductions/mo-491880.R1.lean#L31-L146)
from the merged [Left to Solve PR #256565](https://github.com/lefttosolve2/open-math-agents/pull/256565).
It removes project-specific imports, changes the namespace and combines the
two directions in one theorem. Stanislav Shalunov (@shalunov) directed this
AI-assisted work. See [formalization.yaml](formalization.yaml) for the roles of
AI agents, sources and limits of review. No priority or peer-review claim
is made.

Use Lean and Mathlib `v4.35.0-rc2` as pinned in the project. From this folder:

```sh
lake exe cache get
lake build
```

The one deliberate placeholder in the statement module is expected. The
solution does not import the statement and has no placeholders. For the
additional independent-kernel checks, use the
[Palomar template's verification procedure](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh)
or [the registry verifier](https://submit.palomar-registry.org/llms.txt), using this project’s `comparator.json`. Direct Lean 4.33.1 replay is not a substitute for
the registry's pinned build and Comparator checks.
