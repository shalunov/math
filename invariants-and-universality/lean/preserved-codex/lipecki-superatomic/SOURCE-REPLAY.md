# Source replay and scope

The unchanged source and original verification records prove the affirmative answer to Lipecki's question following Theorem 4(a), p. 594, in [Order-theoretic properties and separability of some sets of quasi-measures](https://link.springer.com/content/pdf/10.1007/s11587-018-0373-0.pdf#page=14). The original theorem assumes that the base charge is atomic; the question asks if it suffices that it is separable. The checked result needs neither condition: for a countable superatomic second algebra, the extensions of every finite positive additive base charge to the algebraic join lie in a single principal band. The same controller gives ε–δ absolute continuity of every extension. It is not required to be itself an extension, and δ may depend on the extension. The assumption (*) of Theorem 4(b) is not used. This is the complete answer to that question and the countable sufficient direction of the monograph paragraph `geo:q:superatomic`, not the separate arbitrary uncountable-generator characterization or a new numbered theorem.

Original producer commit `390f6df5761f50fcf753c3233c191e5471e034a2`. Archive SHA-256 `2e677bbc977dc270defbdf0e66b8e14f8ce92f5366363cf3b3475fb587e96ec9`; original manifest SHA-256 `4d48837634bef348cdaf3b1522e3842277f207135935cea468bc75f61b02dc42`. Every original digest was verified. The source-only package has seven modules, and the producer's records report seven scoped kernel checks (exit 0) and 13 named stock-only axiom checks. These are preserved receipts, not a newly run proof check. No compiled object files are included. Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned; no monograph imports are needed.

With the matching precompiled libraries, set `MLROOT` to the Mathlib checkout and `LEAN_BIN` to the matching Lean binary directory, then run from this directory:

```bash
sha256sum -c SHA256SUMS
mkdir -p build/Lipecki2018
bash lean-local Smoke.lean
bash lean-local Stone Charge Rows Mixture Control Band Answer
bash lean-local Client.lean
bash lean-local checker
```

The original object hashes in `receipts/Objects.sha256` describe the producer's retained environment. Exact checked theorems including `Lipecki2018.after_theorem_4` and `Lipecki2018.common_controller` appear in `receipts/Client.txt`. The proof works on actual set algebras and real-valued additive functions and derives the controlling charge by explicit partial rows and their weighted mixture.
