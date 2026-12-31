# Source preservation and warm replay

The two unnumbered applications in §8.3, [Lutz–Siskind Question 4 and Question 5 (Baire case)](https://arxiv.org/pdf/2305.19646v3#page=43), use the ordinary Lean determinacy hypothesis. They do not change the denominator or numerator of numbered-result coverage. See the original [statement comparison and verification notes](README.md).

This source package preserves the producer's exact files and original receipts (commit `ad509bbe7f38ee89ba0c3c7bd5a78347f634181a`, source archive SHA-256 `d6dd32b919122ca3fd12564943717d172176efce83c9226a435c4c0098e9ce76`). The producer checked the two new modules separately and their clients (three and six stock-only axiom reports, respectively), and performed a named kernel replay of each. The nineteen donors compiled during the original proof run and seven reused donors are already-published source modules. Their exact Git blobs and SHA-256 digests remain in [the donor roster](receipts/Donors.tsv) at [the public donor revision](https://github.com/shalunov/math/tree/4388a9a6b6d838e22aac4fea3f09a6f4bc0159d1/invariants-and-universality/lean). No copied donor sources or compiled objects are published here. No independent Lean replay was performed during publication staging.

For exactly retained warm inputs, from this directory run:

```bash
bash replay-warm.sh /path/to/retained/donor-release /path/to/retained/upstream /path/to/mathlib-parent
```

The first argument contains the already-compiled donor `objects/` output, the second the original retained `build/` and `stock/` roots, and the third the original `deps/mathlib/` tree with its already-compiled dependencies. The wrapper checks the original producer manifest, recorded donor, reused source/object, and Mathlib input fingerprints, and toolchain pin before invoking the two original module-specific verification commands in a separate working copy. If these paths, objects or pins are absent or wrong, it refuses replay; it does not rebuild the old closure or install dependencies. It does not certify unlisted transitive dependencies or recompute historical receipts. For a differently organized existing warm build with verified equivalent inputs, follow the producer's [direct replay instructions](README.md#verification) rather than treating a missing path as a failed proof.
