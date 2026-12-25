# Verification records

## Actual nominal §3.7.2 join

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The original producer's exact commands and exit reports:

```text
lean --trust=0 -j1 -DwarningAsError=true --root=src -o newobj/IU372Actual.olean src/IU372Actual.lean
EXIT 0

leanchecker --verbose IU372Actual
replaying IU372Actual
EXIT 0

lean --trust=0 -j1 -DwarningAsError=true --stdin <audit.lean
EXIT 0
```

The exact native [compiler stdout](receipts/compiler.log) was empty. The [kernel](receipts/kernel.log) and [six named axiom reports](receipts/audit.log) are preserved without edits; every named declaration uses only the standard axioms. The original thirteen-module compiler/kernel/axiom results are in [the retained transcript](receipts/original-verification.md); these are older checks, not a rerun.

The verified new `IU372Actual.olean` was recorded at 73,824 bytes with SHA-256 `d3368f2a2cc32d809fe794cae147f8e015654af9990f7f8231960845323d37db`. Only digests are published for binary objects and for the original 193-row workspace profile; the normal [source order](source-order.tsv) is the independently derived exact repository-path selection. The historical source-order digest below is producer provenance, not a second category module to co-load.

## Immutable bindings and dependency selection

All book paths below are relative to `invariants-and-universality/lean/`.

**Public §3.6.1** at `shalunov/math` commit `ce1cb5e47ff60709105a8ea127d370d78c07521b`.

| Path | Git blob |
|---|---|
| `preserved-codex/361/source-order.tsv` | `60725779890fd622bf93dd24c052dbf507131542` |
| `preserved-codex/361/src/IU361ActualSingleRows.lean` | `51b227c50f583207eee918eb293e47ddc64b55d3` |
| `verified/post-halfway/IUBorelCategoryStock.lean` | `ddf93ec69dbd363f84a9abdc1215a5d30d4bf25a` |
| `marked/TauKU.lean` | `4e7cd5eadc7d2bf4a74c98a70ee2115fa7d7efa2` |

The 38,141-byte public source-order file has SHA-256 `3a01968a288aa47a469fde01b429b2d3f3b27b907ff108ec7a2d3a638e42d388`. All 172 source bindings matched their Git blobs and every recorded SHA-256.

**Original §3.7.1 and §3.7.2** retain the original book pin `f4cbfc2abf830d26f62d1f469b82d88c4a2a715b` and the supplied thirteen-file addition.

- `preserved-codex/371/source-order.tsv` Git `56faa9d300ea5e2f36b5bb18e14594731d6c98be`.
- `preserved-codex/372/source-order.tsv` SHA-256 `e25fa530c8f65ec8726b48e75d75e292d08a0b89b24aa5d49452e1979b539356`.
- `preserved-codex/372/src/IULargest.lean` Git `dbf4d2c61fdb2ef8c55a6accc94f0ab90fda73cd`.

The isolated dependency set contains **193 book modules**, comprising 22 compatible preserved objects and 171 previously absent objects. The original narrow category object was excluded. The wide and narrow sources have the same 4,367-byte namespace body, SHA-256 `fbdefd0a059e7dca22b3742d269c9b57452ad506345e91f3c8f5a198e8bb4184`. The direct category consumer remains the unchanged `IUCategory`.

| Module | Source SHA-256 | Actual imported `.olean` SHA-256 |
|---|---|---|
| `IU361ActualSingleRows` | `3e61d47d9a15af23d8456cd077f7f0517688ef38b17c4ce2dbfd225736d42922` | `4a4b6d09c01f0139db336d1e9423e7f68b3ba2d007545c89d58c971aef8b7e35` |
| `IULargest` | `b1708a102dddbf38c19d59366ae804f00c068c61d3ee93aec62e16e2528abd53` | `fbad486d81a9c0743bcc8ba7cf44dcc0608c886d2f233b0e4734eb4aa4b61e52` |
| `IUBorelCategoryStock` | `33621a1c96f0055e564e819b93a8805d6681ad428507628dd3d39b321c2b53ad` | `db112f00e44d8660b55f281a6274e05b7bd79b617e1ba5913decfeaf4729a110` |
| `IUCategory` | `faa214dac264da8d6c7caa5bc24582a1cf54d799d86b62e6590e3db8ac361664` | `e25624d8bfec9fbab7b92662e4737e1e2e352c5d60f6f994e42408964c7d3e0c` |
| `TauKU` | `f4e77a05839d2b8da653bfa608b1642a7eb3e32fecd7bb7fa8528cbd7352ce69` | `5aa793e9b2f1d048fc749abb0ab5c1dbe325b1b9c62570624621caefccd83dd7` |

The reconstructed §3.6.1 endpoint object matches the supplied public receipt digest exactly. The combined local 193-row `profile.tsv` is 62,606 bytes with SHA-256 `07218ef12e82b09685b2fa2b449fd9f795993aaa7dd5f77e5557a25c7e3ae6ab`.

The reference to the earlier §3.7.2 source order above is historical producer metadata. The 194-row revised source selector in this release includes the joint wrapper's actual public dependencies and is not that original file.
