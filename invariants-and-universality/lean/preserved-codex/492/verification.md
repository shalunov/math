# Recorded verification for §4.9.2

Lean **4.35.0** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and public repository pin [`6fcbf322f7427c66d562949b1380a8b2cf5c36c9`](https://github.com/shalunov/math/tree/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/lean).

The original follow-up verified the unchanged `IU492PrimeExtensions.lean` **against the genuine named imports**. It recorded 193 project dependency materializations (175 public baseline and 18 preserved-package modules), all successful, and 162 required stock imports. It reused the earlier checked `IU492Simultaneous` object unchanged. Neither the unrelated threshold branch nor the §7.4.3 final terminal was built by this follow-up.

| Check | Original invocation (output path shortened) | Result |
| --- | --- | --- |
| Terminal compiler | `lean --trust=0 -j1 -o IU492PrimeExtensions.olean IU492PrimeExtensions.lean` | Exit 0, empty stderr; [exact stdout](receipts/terminal.stdout) |
| Separate targeted kernel | `leanchecker -v IU492PrimeExtensions` | Exit 0, empty stderr; [exact stdout](receipts/kernel.stdout) |
| Separate nominal axiom query | `lean --trust=0 -j1 --stdin` with `import IU492PrimeExtensions` and `#print axioms InvariantsUniversality.PrimeExtension.printed_prime_extensions_4_9_2` | Exit 0, empty stderr; [exact stdout](receipts/axiom.stdout) |

The terminal uses only `propext`, `Classical.choice` and `Quot.sound`. The original exact patch had SHA-256 `294acf872a5b5be375a894679cc2d64ddcda40e634dfac66dafa55b21eee1761`. Source identities and the three exact stdout identities are in [SHA256SUMS](SHA256SUMS). The original compiler reported these object identities (objects are not included):

| Module | Object SHA-256 |
| --- | --- |
| `IU492Simultaneous` (unchanged) | `c8003a86f5272c55395b3db9eca7f087f9150200a27b61e0c7fb2716bf5e35b9` |
| `IU743OriginalDiffuseMarginals` (genuine named import) | `787c6e9eedd6a0dab46c62c906d72e8ec95cd8ee8b8871d9bd599ba8cb7b4cda` |
| `IU492PrimeExtensions` | `ef5967eb47a2ce54849cb72caa79f5bb2ebaaeb3f4a16593863129bf0d3cd2b3` |

The portable [source order](source-order.tsv) was independently reconstructed by traversing the public [baseline import manifest](../743/receipt/public.tsv) and [preserved-package order](../743/source-order.tsv) from `IU743OriginalDiffuseMarginals`. This finds the same 175 + 18 modules and verifies each Git blob at the producer pin and on the release parent. It is not a copy of the producer's full workspace receipts archive, which is not included. No publication-time compilation or replay is claimed.
