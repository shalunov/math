# Typical constant selection · Theorem 9.2.1

The only new mathematical source is `src/IU921Printed.lean`. The endpoint at lines 187–200 is
`InvariantsUniversality.TypicalConstantSelection.printed_9_2_1`.
The [printed theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L2032-L2074)
have Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. All book proof providers come from
[6942d50582e4eff0cf241a90741c523e02d4bcdc](https://github.com/shalunov/math/tree/6942d50582e4eff0cf241a90741c523e02d4bcdc/invariants-and-universality/lean).
The optional observation on empty sections following the theorem is outside this result.

## Proof and scope

* Lines 17–101 give the E₃ reduction. Natural bit masks enumerate exactly the finite edits of a row. Attaching the row number prevents a match in a different row. The measurable real embedding preserves equality of ranges. The §9.1.1 theorem `ranges_to_structures` supplies the countable-structure classification. The empty exceptional window gives E₃ ⊆ F.
* Lines 103–139 code an entire Vietoris compact by the basic opens it hits. The bits are measurable. Closedness separates any point absent from a second compact by a basic open, including when one compact is empty. The decoder inverts this code on its image and returns the empty set elsewhere.
* Lines 142–178 give a global measurable enumerator using the existing missing marker and tag. The set of hit codes inherits invariance of the whole decomposition range. `Listed.regular` and the two public bit-change capture theorems supply the exact `Labels` data on one family and one decoder. The cover holds for every parameter. The capture theorems are exported by `IU211Capture` over `IU211Actions`.
* Lines 180–200 apply `OrbitCompact.invariant_compact_decomposition` to the Borel field, then `selection_of_labels`. The endpoint assumes only Borel measurability, F-invariance and σ-compact nonempty fibres. It treats every Borel selector on the fair product and the residual product, with a separate common point for each reading. Each point satisfies the original hyperarithmetic implication. The published receiver uses complementary computable projections for the field and digit graph. See the exact type, proof application and definitions in `receipts/audit.log`. The fresh audit also checks the statement with `OrbitCompact.FieldInvariant` by definitional equality.

## Immutable import resolution

The provider lists are ordered and carry the original paths, Git blobs, SHA-256 digests, imports and namespaces. Resolve them at the public commit above. No book provider is edited or included as a second source delta.

1. `receipts/original911.tsv` gives the 140 providers in the transitive cone of `IU911Pullback`. Two independent tests or examples in the source order are outside this cone. `receipts/original921.tsv` gives the published 21 prerequisites, two pair receivers and 20 ordered sources. `IU211Capture` is separately pinned from the §2.1.1 order. Only the first 18 of those 20 sources are imported by `IU921TypicalConstantSelection`. Both validation modules were compiled as well.
2. The roots share the exact `TauKU`. They publish two import headers for `IUBorelCategoryStock`. The §9.1.1 manifest uses `ddf93ec69dbd363f84a9abdc1215a5d30d4bf25a`. The §9.2.1 manifest and final import use `5b90705e730a7d0fa50043d121a81a7645f99b32`. Source bytes from the namespace onward agree. The comparison logs for both definitions and the fully explicit types of both theorems are byte-identical. See `selection.log` and `category-lib*.log`.
3. An exploratory build using the narrow header for every source lacked the finite-function Encodable instance at `IUCountableNovikovJointTree`. The resolved build uses each original source order in its own environment. The §9.1.1 objects that depend on the broader header were built with that header. The other objects are shared by identity where possible. All compiled sidecars, including IR signatures, travel with their objects. The final search path resolves each name once and uses the narrow category object. The broad header's dependency `IUMarkedOrbitKechrisLouveauStock` is already imported independently via `RightCosets` in `IU911Orbit`. No public dependency is lost.
4. `joint.tsv` lists 182 unique provider names with both validation modules. `receiver.tsv` is the actual 180-provider cone. `builds.tsv` records 183 successful provider compilations including both category editions, with source, object, command, exit and log hashes. The two provider log directories contain the matching compiler outputs. `objects.tsv` includes sidecars. `resolution.tsv` identifies final object selection. `cone.log` reports the actual module names and declaration owners from a fresh Lean import. `loaded.tsv` binds all 4,958 loaded modules including stock dependencies and the new module to their unique path and SHA-256.

## Checks and reproduction

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The raw commands, output and exit codes for `coimport`, `compiler`, `kernel`, `audit` and `cone` are in the corresponding .cmd, .log and .exit files under `receipts/`. The strict compiler emitted zero bytes. The separate named kernel log records `replaying IU921Printed`. All five checks exited zero. The 22 named declarations use at most propext, Classical.choice and Quot.sound. See `axioms.tsv`, `verification.log`, `input.sha256` and `object.sha256`. The archive contains the source and verification records. It identifies compiled objects by hash.

Verify the extracted payload with `sha256sum -c SHA256SUMS` before reproducing. Use a separate fresh location for any reproduction. The scripts use the original working path `<ORIGINAL-PROOF-ROOT>`, Bash, Python 3.11 or newer, the pinned stock installation at `<LEAN-ROOT>`, a clean pinned Mathlib checkout with Lake dependencies and cache tool at `<MATHLIB-ROOT>`, and a clean public checkout at `<ORIGINAL-PROOF-ROOT>/base` with both revisions available. The following recipe reconstructs the resolved provider selection and checks from public source. The scripts skip the unsuccessful single-header experiment. Parallelism only affects independent providers. Run in a fresh reproduction directory with the scripts, src and the .lean audit inputs in receipts. Keep original receipts separate.

```bash
set -eu
python3 select.py > receipts/selection.log
bash setup.sh > receipts/setup.log 2>&1
echo "$?" > receipts/setup.exit
source env.sh
python3 build.py
python3 lanes.py
bash category.sh
bash check.sh coimport
bash check.sh compiler
bash check.sh kernel
python3 prepare_audit.py
bash check.sh audit
bash check.sh cone
source jointenv.sh
python3 verify.py
```
