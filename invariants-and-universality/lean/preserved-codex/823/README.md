# Eventual membership in ideals (§8.2.3)

[Printed statement](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/InvariantChoice.tex#L208-L212) · [Lean theorem](src/IU823Scope.lean#L12-L35) · [Expanded statement and axiom audit](checked/logs/control.log)

`IU823FO.printed_eventual_membership_8_2_3 : ∀ M : IU823FO.Model, IU823FO.Printed M` asserts the original cone conclusion for any internally coded assignment of Turing ideals, without an invariance assumption. Given the original eventual membership of each degree, the proof produces one internal cone base above which each real's own degree is in its assigned ideal. The membership interpretation of the ideal assertion and of AD is checked separately in [the interpretation module](src/IU823Interpret.lean).

The theorem is proved for arbitrary pure-membership models of the stated ZF axioms and internal AD, including nonstandard models. It does not assume transitivity, an externally standard omega, or internal Choice. The original tapes, degree classes, joins, graph-backed ideal fields and all payoff sets are internal. The computation predicate is proved equivalent to the model's finite programs with execution tables. No assertion of existence or consistency of a model is made. The independent [transitive specialization](../823-transitive/README.md) remains unchanged.

## Original verification and exact inputs

The only project dependency is [CohenModel.lean](../16410-scoped/CohenModel.lean), Git blob `cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9`, with the stock Lean 4.35.0 compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The nominal [source order](source-order.tsv) and original [compiled manifest](checked/manifest.tsv) identify the checked sources and objects. The original [command and status transcript](verification.log) records 28 successful trust-zero checks and 28 separate named kernel replays; only the original build-root prefix was removed. Its unmodified SHA-256 is `82d023c3310d9ba1410e7a34fa4962aededa262ac17c7cf431e8cdec1cca0029`. All original raw compiler, kernel and audit logs are retained. The two unused-variable warnings in the final module concern the printed domain and nonemptiness hypotheses kept in the theorem; warnings-as-errors was not used.

The original 80,961-byte source archive (SHA-256 `ec3a998c6a8b259fc3228c88734f8105999e3d0c5c4b2a276c3f0b219d7bf77b`) passed all 91 member checksums. Source is preserved unchanged, and no archived binary is published.
