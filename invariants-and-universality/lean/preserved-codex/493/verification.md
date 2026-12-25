# Original verification of §4.9.3

Lean 4.35.0, Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The exact final module passed the producer's compiler with `--trust=0 -j1 -DwarningAsError=true`, a separate targeted `leanchecker -v IU493OneCofinalChain`, and a separate strict imported axiom query. All three exited 0; stderr was empty and the compiler emitted no stdout. The checked [kernel stdout](receipts/kernel.stdout) and [axiom stdout](receipts/axioms.stdout) are the original bytes. The final declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

| Source module | Bytes | Source SHA-256 | Producer object SHA-256 |
| --- | ---: | --- | --- |
| [IU493OriginalStageProducts](src/IU493OriginalStageProducts.lean) | 10831 | `972a573743be1a1e1d787b466df445dfd4ae9f5b338f306610f58979348e8d99` | `dd0dfa750df10c4a39bf214c402039dbd16bed21902d70b931e9067056fd5e7a` |
| [IUPrimeChainDegreeJump493](src/IUPrimeChainDegreeJump493.lean) | 7404 | `74a37bdaf698873411f94152f52a07b31046b21144f244c87473c326fa2aba94` | `f56b0e95542848881ac2bdf7363814f1dc5da2f4ccc26599f4724957a8928e2b` |
| [IUOriginalStageWadge493](src/IUOriginalStageWadge493.lean) | 3068 | `344bfce24759a79e3f45ee088f305917874b5f58d16010c63390f8d1240899f0` | `4b314c830c47a426221be05955f9322f9ac8325eb6c622f151465d2750ca0af6` |
| [IUBorelWadge](src/IUBorelWadge.lean) | 12785 | `38db48c5ac9348bf7c0bbd5f6b608a6a683a05cf5d1b1cb7183f72b8ca9b5348` | `bfd682b84ebd6d9beb4465cf6dbdcb21e28d45034ca074aff6d96ee78e4c47b4` |
| [IU493OneCofinalChain](src/IU493OneCofinalChain.lean) | 4191 | `a971d53c95fcd2043c2b4913589bcb4b7c83e7b7ee5519fdfec7994655db8722` | `86eba1702e8171abe4b66355e93ddc5e7d03dc7c076c0826761aaac3ca0d8690` |

The first four rows are the actual named imports and object hashes from the final check, not substitute signatures. Their original producer evidence records:

* `IU493OriginalStageProducts`: strict trust-zero compiler, targeted kernel replay, and a separate axiom query, all successful.
* `IUPrimeChainDegreeJump493`: strict trust-zero compiler and separate named kernel replay successful; standard axiom output recorded for the degree/primality endpoints.
* `IUOriginalStageWadge493`: strict trust-zero compiler, targeted kernel replay, and exported-proof checking successful. Its original comparison argument is discharged at the final call by the actual `BorelWadge.comparison`.
* `IUBorelWadge`: warning-as-error compilation and separate stock kernel check against the preserved LeanPool Borel determinacy engine; the original audit records only the ordinary axioms. The final module consumes the exact comparison source and object identified above.

[Source order](source-order.tsv) is independently reconstructed against the exact public repository paths and original direct imports, not a claim to reproduce the unavailable producer workspace manifests byte for byte. The release reused existing source and historical checker output; it did not recompile any module. No compiled objects or proof archive are included.
