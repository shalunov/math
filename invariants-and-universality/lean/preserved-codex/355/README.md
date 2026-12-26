# Proposition 3.5.5: Complexity can drop on an invariant comeager restriction

[Printed statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/homogeneous.tex#L454-L513). The unconditional theorem [`IU355.printed_pins_drop`](src/Drop.lean#L6-L18) uses the literal Borel relation `F = Δ(2^ω) × J₁` with meager classes, provides a continuous injective reduction into every comeager restriction, and proves both directions of the global jump degree `J₂` and restricted degree `J₁` on the same Borel invariant comeager set. It also proves all three strict nonreductions. This is an independently checked proof, not a reconstruction of the historical source.

## Reproduction and verification

- Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, extracted Git tree `0db52fa68e6b0c5b917c22bc6383325391a00610`.
- Public inputs were selected from `92b9a32e2e128a06815719ddd8cb05c67257cca6`. [PUBLIC-ORDER.tsv](PUBLIC-ORDER.tsv) records an independently recovered exact backward import order for the 492 unchanged source blobs, using the public source manifests. It is not a copy of any upstream run order. [STOCK-IMPORTS.txt](STOCK-IMPORTS.txt) gives the direct stock leaves. All three public closure digests from the native report match, using `GitBlob + "  " + relativePath + "\n"` sorted by path:

| Source directory | Modules | SHA-256 |
|---|---:|---|
| `preserved-pro/341/src` | 461 | `d73b9ec114fe96303714df096be834c767ee18e3ffebcf1ef3407c567f2e3947` |
| `preserved-codex/pins351/src` | 18 | `bacfdb9b50fcbd50a4e37700e178e29b888446672a78ada2dac01b98bd205c60` |
| `preserved-codex/pins352/src` | 13 | `614a5ed1f8b7d145c3410d4593a184d671c3e97deeaef619e260f1258b8be243` |

Mount the pinned stock closure and unchanged public dependencies on `LEAN_PATH`, then build and check the local modules in [SOURCES.tsv](SOURCES.tsv) order. Native commands with `n` the local module name:

```bash
lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$n.olean" "$n.lean"
LEAN_NUM_THREADS=1 leanchecker -v "$n"
```

The original [compiler and separate named kernel success transcript](receipts/compiler-and-kernel-status.txt) reports exit 0 for both commands for all 11 new modules; all 492 public providers compiled with their existing upstream warnings unchanged. The separate [axiom excerpt](receipts/axiom-audit-excerpt.txt) reports a 63-theorem audit with only `propext`, `Classical.choice`, and `Quot.sound` (or subsets). The full raw logs were not delivered; the original report records their SHA-256 values:

- Complete axiom log: `e1636ef61401006614ac332aed0c97af061e479630c58c709d06c955aac75e55`.
- Concatenated compiler and kernel logs: `50f359b0b3956b8ad2e0614e17b6047c243fe122c7b0ea41eb3ffa75d2001933`.
- Concatenated source bytes in build order, independently rehashed: `e73dca56563ac5e06485662863033580358c5f2fd460e6e79fed0708c35de11d`.
