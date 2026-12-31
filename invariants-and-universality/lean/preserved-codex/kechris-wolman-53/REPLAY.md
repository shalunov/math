# Source preservation and warm replay

The checked application is the unnumbered proof in §9.3 (label `inv:onefail`) answering [Kechris–Wolman Problem 5.3](https://arxiv.org/pdf/2405.15111v3#page=47). It does not change numbered-result coverage. See the original [statement comparison and verification description](README.md).

The source package preserves the producer's exact files and original receipts (commit `d5ed8b8249363895d82967d0cc43f7c26f2574d7`, archive SHA-256 `8da214191f3b23403384d9175e67ff0b1b665235caa578f4853aeeda3ad8469d`). All three new modules have recorded successful named kernel replay and the literal client has 25 stock-only axiom reports. The three already-published donor source blobs listed in [Inputs.txt](receipts/Inputs.txt) were independently matched to [the pinned public source revision](https://github.com/shalunov/math/tree/4388a9a6b6d838e22aac4fea3f09a6f4bc0159d1/invariants-and-universality/lean). All existing compiled objects were reused. No independent Lean replay was performed during publication staging, and no donor sources or compiled objects are included.

With the retained warm inputs available, from this directory run:

```bash
bash replay-warm.sh /path/to/retained/upstream /path/to/retained/rk-donors /path/to/mathlib-parent
```

The first argument contains the original upstream `build/` objects; the second contains the already-compiled `objects/TauKU.*` from the Rudin–Keisler application donor build; the third contains the original `deps/mathlib/` tree and its compiled dependencies. The wrapper verifies the recorded source-package, book-object, TauKU and Mathlib pin fingerprints before running the producer's three-module verification script in a fresh working copy. Missing or wrong recorded warm objects or pins cause refusal, not dependency installation or rebuilding. If some other unrecorded transitive input is absent, the original smoke-check fails before compiling new modules. This wrapper does not certify unlisted transitive dependencies. For differently organized warm inputs with the same verified identities, see the producer's [direct instructions](README.md#verification).
