# Recorded verification for §8.4.7

The producer checked the two exact sources in [SHA256SUMS](SHA256SUMS) in the standalone [module order](order.tsv). The build used Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the repository's [package manifest](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/lean/lake-manifest.json) (Git blob `3316f7c70744059914cf66cb228a68621300f39b`).

| Module | Strict Lean compiler | C generation and compilation | Named kernel replay |
| --- | --- | --- | --- |
| `Remark847Bindings` | Exit 0 | Exit 0 | Exit 0 |
| `PrintedCountabilityEssential847` | Exit 0 | Exit 0 | Exit 0 |

Original recorded commands:

```bash
lean --trust=0 -j1 -DwarningAsError=true -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
leanc -c "$out/$mod.c" -o "$out/$mod.o"
leanchecker --verbose "$mod"
```

The producer also recorded a successful independent unpack-and-check and a separate audit of 50 declarations. The axiom union, including both endpoints, was exactly `propext`, `Classical.choice`, and `Quot.sound`. Independent statement review matched the printed scope and the bound source windows. No new compilation or replay was done for this publication.

This page preserves verification details from the original terminal report; the full raw logs and object binaries are not included. Recorded SHA-256 identifiers:

| Producer record | SHA-256 |
| --- | --- |
| Strict log | `f7400b47030fb1ac2d609840e3cced865c6248e5094e3e8a4c267ee38adf83d4` |
| Axiom log | `51a17fcb105f4cbe9ac999e436445b48aec827029a9bae31d4f9a0f42fe64a49` |
| `Remark847Bindings.olean` | `34e0ee9298cdf30d3212e0c73b94da3635ce806f1a7855804cd22c7bfe339bc3` |
| `PrintedCountabilityEssential847.olean` | `340532ccbcdd1ca7e7b0e948b5a832d1c3508e5949ec0778af3fcc916d9e0ef3` |
