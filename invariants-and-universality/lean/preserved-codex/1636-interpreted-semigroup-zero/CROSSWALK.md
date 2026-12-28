# Printed scope and remaining dependencies

[Boundary-of-Universality.tex, lines 3389–3410](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3389-L3410) has Git blob 3405598aa5649ec089a6998847d2ebdaf4b58f4c and SHA-256 3118fea61b1a720120e929f19cc34d9c648efa93a2412ccbaee0079eb77fda4f.

| Lines | Obligation | Checked scope |
| --- | --- | --- |
| 3391 | Relative to consistency of ZFC | The original GroundGCH suffices for a membership model satisfying ZFC and the checked clauses. A derivation from bare Con(ZFC) still requires a GCH ground and forcing formalized relative to that ground. |
| 3393–3394 | Infinite cardinals and both powers | [alephs](src/ExtensionOmega1636.lean#L67), [regular](src/ExtensionRegular1636.lean#L31), [projection](src/ExtensionFace1636.lean#L15). The checked ω, ν, Λ, θ are successive initial ordinals. The internal powerset of the natural index set has size Λ. Each of the internal powersets of ν and Λ has size θ. |
| 3396, 810–811 | Λ^ω = Λ and a universal Λ-square | [exponent](src/ExtensionExponent1636.lean#L91) uses the actual ω and Λ function set. [change_square](src/ExtensionSquare1636.lean#L57) gives the ordinal square. Every target and both label maps are internal graphs. |
| 3396, 812–815 | Guessing sequences | [guessing](src/ExtensionGuess1636.lean#L30) verifies the Λ by ν matrix, strict increase, nonzero limit values below Λ and a whole row in every internal club. The cardinal inequalities follow from succession and the displayed powers. |
| 3396 | Fσ tests | [fsigma_graph](src/ExtensionFSigma1636.lean#L37) and [natural_order](src/ExtensionOrder1636.lean#L58) give one internal family for all bits, with the correct finite-prefix order. |
| 3397, 818–838 | Positive varieties | The named donor results are retained. The ordinary internal group, Lie algebra, associative ring, associative algebra and zero-semigroup assertions for all identity sets and allowed fields have yet to be interpreted and proved. |
| 3398, 2515–2535 | Standard Borel assertions | [all_kunen](src/ExtensionKunen1636.lean#L71) and [borel_decoder](src/ExtensionBorel1636.lean#L67) verify Kunen and a single Borel relation at every internal size up to the continuum. Borel tensor, group, fixed-law, alternating, family and fixed-output hosts remain open. Named binary tensor universality supplies no standard Borel presentation. |
| 3398, 2871–2878 | Multilinear cycles | Countably many internal sorts and symbols, arbitrary internal positive finite arities, shared sorts, repetitions, cycles and the unary case still require the construction in the interpreted model. |
| 3398–3399 | External minima | The exact minimum θ over arbitrary ambient reduct hosts in the interpreted model remains open. Both the lower bound for every smaller family and the attained upper bound are needed. |
| 3402–3409 | Proof via the locked block and continuation | The original witness retains g, L, F, e, W, the relative ccc and density, preservation and named facts. The [main theorem](src/IU1636Extension.lean#L37) adds a nonempty family of interpretations for that same product. |

## Where application of the existing host proofs stops

The first unfilled Borel implication is the **internal** analogue of IU.Model1636.borelHosts_of_kunen at an arbitrary infinite set K admitting an internal injection into the reals. Its ordinary input is InvariantsUniversality.KunenBorel.Kunen on a Lean type. Extension.all_kunen has the corresponding assertion over actual subset objects and internal countable sequences. The audit records both definitions and the exact ordinary heads. There is no justified substitution of one for the other.

* [product_outside_trace](src/ExtensionAmbient1636.lean#L47) proves that any injective presentation of the real objects in a measurable space with measurable singletons has a countable measurable subset whose trace is represented by **no** internal set. It pulls this set back along an internal injection of ω into the reals. If represented, it would be the standard cut, an inductive proper subset of the least inductive set.
* [unbounded_arity](src/ExtensionArity1636.lean#L38) gives an internal successor arity whose position set cannot inject into any ambient Fin (n + 1). This obstructs substituting an ordinary signature in InvariantsUniversality.BorelCycles.borel_multilinear_operations for all internal signatures.
* [ambient_bound](src/ExtensionGround1636.lean#L67) shows that even Arithmetic U forces the ambient continuum to be at most Λ by internally embedding the checked ground reals. A same-ambient construction on arbitrary grounds therefore has an additional cardinal restriction. A relative consistency proof must allow the initial model to change.
* IU.Model1636.varieties_of_data uses ordinary Cardinal, Group, LieRing, Semigroup and type-indexed families. Steps.ordinary_hosts requires ModelData Prop. Neither accepts the interpreted graph quantifiers. Truth for SetFormula transfers membership formulas. It does not by itself translate a proof about ambient Lean types into a derivation about those formulas.

These results delimit direct transports. They do not refute the printed theorem or exclude an internal proof. The archive claims no whole-numbered credit.
