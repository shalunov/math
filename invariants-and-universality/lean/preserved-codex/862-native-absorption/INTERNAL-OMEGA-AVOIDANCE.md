# Section 8.6.2: internal enumeration avoidance from NoFreeOmega

[`avoids_enumerations_of_no_free_omega`](src/IU862NativeAvoidance.lean#L184) uses only `PointFree` and the literal `NoFreeOmega` input to produce the exact `AvoidsEnumerations` premise of the binary reverse-product theorem. It uses an internal least-index graph, not choice of representatives, and the exact pushforward to the model's own omega. The finite-index cases and nonprincipality comparison are separate checked results.

This does not prove `NoFreeOmega` from internal AD, the forward `UniformSections` input, or any printed countable-power clause. It is an additional checked component, not the full numbered theorem.

Use the existing [44-source pinned closure](PUBLIC-ORDER.tsv) and exact previously published `IU862NativeAbsorption` Git `b9f334e412b805a067d73ab3b10fb7e6b13057b5`. The source-bound original trust-zero/Werror stdin run included that exact prior source and the two new ordinary source bodies. The [raw strict and kernel term audit](receipts/avoidance-strict-and-term-audit.log) records 11 named direct fresh stock-kernel `addDecl` checks, only the standard three axioms, and exact source/audit/combined-input hashes. No independent executable `leanchecker` or compiled target artifact is asserted.
