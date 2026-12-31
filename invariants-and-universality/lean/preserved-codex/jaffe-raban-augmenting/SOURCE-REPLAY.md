# Source replay and scope

Source-only proof supplement for the structural equivalence in [An augmenting path or a tight indicator](https://shalunov.github.io/math/book/?label=inv%3Aaugmenting), answering the Jaffe–Raban §1.3 question in the analytic indicator-cost setting. The checked endpoints `JR.standard_augmenting` and `JR.standard_preorder` cover arbitrary finite lists and permutations; in the preorder case the same Borel set is used in both coordinates. All four analytic hypotheses on the relation, tested set and its two pieces are retained. The subsequent coupling-attainment/optimality statement is not part of this proof supplement. No numbered theorem coverage is added.

The original archive commit is `5965235a4731064ef1ea4816d8b10f82479faa8d`, SHA-256 `968e85d0ee83b7c67b9e54e904fbad6dda0d484e0479957e0bcbacfbc06ec0bc`. All original Lean sources, launchers and verification receipts have been preserved byte-for-byte. The release README is edited for public presentation. All 15 original source digests were independently verified. The three unchanged public donors match their recorded Git blob hashes. The preserved producer receipt reports six newly verified application modules, 57 declarations including 33 theorems, and the 28 application axiom checks (plus one donor-separator axiom check) report only stock axioms or no axioms. This is not a newly run kernel replay. No compiled object files are supplied.

Use Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and an already compiled matching Mathlib checkout `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory, set `LEAN_ROOT` to the directory containing the Lean `bin/` directory and `MATHLIB` to the Mathlib root, and run:

```bash
sha256sum -c evidence/Sources.sha256
bash check.sh
```

The original launcher checks stock and donor hashes, compiles only absent project objects (including the three archived donor sources if absent), checks their recorded hashes and compares the client and incremental fresh-kernel receipts. It does not rebuild Mathlib or fetch inputs. The original evidence lives under `evidence/`.
