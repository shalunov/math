# Countable arity on the inclusion graph

**Checked direct result and conditional transfer, §3.3.2.** See CROSSWALK.md for the original scope and the first outstanding proof. Start with `src/CountMain.lean` and `src/CountReadout.lean`. There are no dependencies on accepted book sources. The only outside imports are the two stock Mathlib modules in `audit/roots`.

For every countably infinite family of countably infinite subsets of Cantor space, the coloring tests for a component of size 2n+3 at bit n. Paths stay inside the family. Repeated values do not count as extra vertices. The Borel lift accepts blank-padded enumerations and has an explicit continuous right inverse. Outside the valid domain it extends the same test by ignoring all finite rows. The transfer theorem requires the displayed induced graph premise.

## Verification

- Lean 4.35.0, git `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib git `56a005855ea17e0b0958f73ec801ae140b0a1679` with its matching built dependencies.
- `receipts/strict.log` records nine source hashes and successful compiler invocations at trust level zero with warnings as errors and implicit variable inference disabled. It also records eight type checks and 45 axiom reports. Four of those reports are axiom-free. The only dependencies reported in the others are drawn from propext, Classical.choice and Quot.sound.
- `receipts/kernel.log` records fresh kernel replay of the nine modules starting only from the external imports. The harness rejects duplicates, axiom declarations, unsafe or partial declarations and references to sorryAx. It checks each resulting name and the presence of new targets. All 124 constants, including 89 theorem entries, passed. The counts include generated declarations. No skipped declarations and no project axioms.
- `receipts/leanchecker.log` records separate successful stock leanchecker runs for each new module.
- `SHA256SUMS` covers every member except the checksum file itself. No compiled objects, caches or prior project sources are bundled.

From this directory, with the pinned Lean binaries on PATH and the matching prepared Mathlib checkout, use a fresh output path.

```sh
sha256sum -c SHA256SUMS
bash verify.sh /path/to/mathlib /path/to/new-output
```

The script checks the pins, obtains the Mathlib search path via Lake, compiles only the nine supplied modules in dependency order and runs both replay checks. Logs and compiled outputs go to the new directory.
