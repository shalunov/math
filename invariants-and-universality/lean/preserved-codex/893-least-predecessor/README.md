# The least random predecessor after a generic extension

Theorem 8.9.3 in [the monograph](../../../Source/martin-mixed-products.tex#L34). Printed statement checked at public commit `58b15c0d77d38f141c1c5504aa5cdebec8342b90`, source blob `1f9b3cf52d661a104f8a57a5330a30849a5b6f42`.

* `Predecessor.Ordinary`: [LeastPred.theorem_one, recover, prescribed, least and degree_reader](Predecessor/Ordinary.lean).
* `Predecessor.Model`: [LeastPred.Internal.theorem_one and theorem_one_ad_dc](Predecessor/Model.lean), for an arbitrary internal model, with all natural numbers, oracles and programs in that model. The AD-only fair-cover theorem and AD+DC oracle-coded form are separately stated.

The result uses two partial forward programs computing the two output names and a partial reverse program. It quantifies over every prescribed relative 1-generic, and over all pairs of output reals simultaneously inside the conull quantifier. The least degree belongs to the set of actual random predecessors above the cutoff and is below every member of it. This is an unconditional ordinary theorem and an internal theorem with the stated AD+DC hypotheses; it does not assume an invariant function or the conclusion as a premise. Reverse-order and longer-word results are not asserted by this package.

## Incremental verification

All 40 new modules and five named-client files are ordinary source files. They reuse the exact checked [A.4.5 package](../a45-first-jump/README.md), including its pinned A.4.3 and Mathlib providers. Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The complete list of direct external imports is in [external-imports.txt](external-imports.txt), and old object/source identities are in [external-warm.sha256](external-warm.sha256). No old source is copied into this package. The five historical archive hashes are provenance only.

Starting from an already prepared and checked A.4.5 workspace whose pinned objects match, run:

```bash
FJROOT=/absolute/path/to/checked/a45-workspace bash check_new.sh
```

The command refuses a missing/mismatched warm dependency, compiles only the 40 new modules in dependency order, compares original object hashes, and checks the exact five clients. It downloads nothing and never rebuilds A.4.5. The original named-check receipts are retained under [receipts](receipts/). The final mixed client checks 26 new roots and repeats five ordinary endpoint checks; all 31 report only propext, Classical.choice and Quot.sound. Earlier lead and delta clients report 84 and 24 checks, and the scalar providers report 101 and 121 checks, each using only these axioms or a subset. These are recorded incremental checks, not a new independent replay of the old closure. Archive, file, object and source closure inspection was performed at packaging; the fresh mixed client was checked in the original warm worker, not run again in a separate environment at packaging.
