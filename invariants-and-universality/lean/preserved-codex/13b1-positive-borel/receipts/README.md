# Verification of Theorem 13.B.1

The [ordered source lists](../ORDERED-SOURCES-01.tsv) describe the complete import graph, including monograph modules whose declarations do not occur in the final proof term. We staged 6,298 original sources in a clean directory and compiled each with Lean 4.35.0 on x86-64 Linux. The stock dependencies used Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lean source archive of that revision matched all 9,220 local Mathlib Lean files. The original monograph objects were excluded from the search path.

The build started with the available dependencies. Once the remaining original sources were recovered, the second queue compiled the rest against those same fresh outputs. The two queues were disjoint. Every module passed the command shown in [the terminal compiler record](terminal.strict), with its own name in place of the terminal module. The source and rebuilt object hashes matched the original records for all modules. The independent kernel receipt is from the original verified run. The declaration list generated from the rebuilt objects matched the original byte for byte (SHA-256 `27c5c14a139c70a67d216473c9d81cdaadb73af38eca6a05ea15e7b4f29bcd95`).

The eleven `strict-*.tsv` files list each object SHA-256 and compiler log SHA-256 in source order. Each log has the compiler version, command, optional compiler output, source digest, object digest and pass line, in that order. [Compiler output](compiler-output.txt) groups the nonempty outputs by module. These object hashes record this run. The [portable replay](../replay.py) checks source hashes, dependencies, proof types, axioms and the kernel result independently.

| Check | Evidence |
| --- | --- |
| Named module | [Stock leanchecker output](named.log) for `IU13BMountPolicyCodePositiveBorel` |
| Statement | [Type audit](../kernel/Audit.lean) checks `Large.Printed` and expands the quantifiers over a single resulting model. [Output](types.log) includes both checks and the definitions of the two tests and consequences. |
| Axioms | [The axiom report](types.log) lists only `propext`, `Classical.choice` and `Quot.sound`. |
| Independent kernel | [WholeKernel.lean](../kernel/WholeKernel.lean) starts with [eight Mathlib modules](../kernel/bases), rejects new axioms and unsafe or partial dependencies, and replays the declarations reached from `IU13B1.positive_borel`. [The replay](fresh.log) checked 18,820 declarations from 4,464 monograph modules and compared the final type. The run writes the individual module and declaration names to `kernel/root-declarations.tsv` in the output directory. |
