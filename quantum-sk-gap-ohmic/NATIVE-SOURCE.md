# Quantum SK gap-Ohmic dichotomy: historical Lean source snapshot

This note describes the [immutable Lean 4.33.1 snapshot](https://github.com/shalunov/math/tree/4ae97de0c43d47eaa4afa181d03192607da9b011/quantum-sk-gap-ohmic), not the current Lean 4.35.0 source. For the current build, see [Lean verification in the README](README.md#lean-verification). The historical source tables below describe that immutable commit.

This is a source-only record of the original Lean 4.33.1 proof project, for archival reference. It is not a verified build from source, a Palomar submission, or the later toolchain port. It contains no compiled artifacts or private manuscript material.

The main theorem is `SK.gap_ohmic_dichotomy` in `src/SKOriginalArticle21.lean`. It binds the concrete original telegraph prior, establishes that the threshold lies strictly between one and two, and gives the original-model hard local gap above the threshold and Ohmic behavior at it. The conclusion immediately below the threshold concerns existing cold accumulations of the specified strong-support phases; it is not a claim that all low-field phases exist or are unique.

## Historical verification and scope

Stock Lean 4.33.1 independently accepted the exact theorem type and proof in an empty kernel on December 20, 2026 UTC. That replay checked 87,253 reachable constants including mutual inductive groups, using only `Classical.choice`, `Quot.sound`, and `propext`. It used a distinct locked build with Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.

In that build, 1,274 local modules were rebuilt from source under strict checks. Another 479 local modules were carried as locked compiled objects in that verified build. Among the 479, 248 archived sources have explicit recorded links to their corresponding carryover objects. The other 231 candidates (166 archival references only and 65 with provisional links) lack a direct source-to-object receipt. Their files are included here, byte-for-byte as identified by the source inventory, not newly compiled or attested as emitters of the carried objects. A successful kernel replay of the historical object closure does not verify a clean build or replay from this archive.

The snapshot retains the original module headers, including 268 legacy headers, and does not assert compatibility with Palomar or any newer toolchain. The matching Mathlib and Lake dependencies are not vendored here.

## Inventory

- `SOURCE-INVENTORY.tsv`: module, relative path, exact source hash, evidence status, and direct local imports for each of the 1,753 source files.
- `SOURCE-ALLOWED-PATHS.tsv`: relative source paths and their SHA-256 hashes.
- `MATHLIB-DIRECT-ROOTS.txt`: explicit imported modules from the separate pinned Mathlib foundation.
- `VERIFICATION-HISTORY.json`: sanitized historical build and independent kernel-replay facts; not a receipt for an archive-only build.
- `SHA256SUMS`: from the project directory at the historical commit, `sha256sum --check SHA256SUMS` verifies the archived payload without invoking Lean. On current `main`, the regenerated `SHA256SUMS` checks the current payload.
