# §8.8.5 · Same-model commutation and Borel hulls

**Scoped proof. The complete numbered theorem remains open in this delivery.**

[Printed statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1274-L1320) in Invariants and Universality, Chapter 8, label `inv:t:q`, TeX blob `2cc034353cd9a50c6549fd7924becdadce71f143`. The printed proof invokes [stability and fair sections](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L272-L301) and [representation](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L675-L693). The [coverage snapshot](https://github.com/shalunov/math/blob/1a1caacb8a82d1494abad1db7d5e257674e903db/invariants-and-universality/lean/Recent-coverage.md) records §8.8.4 and the scoped §8.5.1 reductions. No public write or numbered credit is requested here.

## Checked mathematical content

One [endpoint](src/IU885ReceiverBorel.lean#L61) is `InvariantsUniversality.Internal884.Q885.internal_borel_commutation_8_8_5`. Its only starting assumptions are an arbitrary membership structure satisfying the original §8.8.4 ZF schemas and internal natural-move AD. The reinterpreted §8.4.5 language uses the very same membership relation through `Bind.model` and `IU851.Join.membership845`. Omega, pairs, power sets, tapes, programs, laws, Borel events and all maps live in this structure. No standardness of its natural numbers is assumed.

1. Construct D, Q, the actual quotient projection and internal injections of individual fibres into omega. Feed an arbitrary internal F from D to Q to the exact whole §8.8.4 at arity one. Transport the fair law along the internal one-row coordinate bijection. The constants for all bases form one internal graph.
2. Count finite binary grids and take two compact sections. Compile the reassociation and projection machines and deduce cofinal stability. The proof of commutation below bypasses any upgrade from cofinal stability to a cone.
3. For an ultrafilter W on Q with the literal Martin image property, test all internal relations. Use the same-model §8.2.1 selection theorem to read cone thresholds by a Borel map off a fair null set. Construct a single internal family of closed pieces with uniform finite prefix lookups. A self-delimiting binary address encodes the piece, requested output bit and input prefix. One internal oracle tape serves every piece. The register program for a piece can have internally nonstandard length. Internal induction proves correct halting at each requested bit.
4. A cone of failed agreement would now contain a base whose constant slice passes the test. This proves fair-coin commutation for all such W, including the nonprincipal case. Internal countable choice of open codes gives each exceptional event a single Borel null hull. The hull belongs to the actual `IU845.Borel` algebra and satisfies every internal finite-cylinder outer budget. The endpoint also proves the original `IU845.QuotientMap`, countable completeness, `IU851.BinaryLaw` on Q, and the recoded indicator.

## Exact remaining gate

The fair null test just proved is `Internal884.FairNull`. To use [the public zero–one theorem](https://github.com/shalunov/math/blob/6a69d5b640f81795292694f62fde668b5fd3365d/invariants-and-universality/lean/preserved-codex/845-zero-one/src/IU845ZeroOne.lean#L76-L87), construct one internal graph coin satisfying `IU845.Fair` on the same omega, tape powerset and full cut, and show `IU845.At coin B` at the empty cut on the Borel hulls just obtained. That suffices for the required `IU845.Null` and `IU845.Commutes` tests. The §8.2.2 fair graph uses binary functions and a separate cut and law presentation. The [public §8.5.1 comparison](https://github.com/shalunov/math/blob/6a69d5b640f81795292694f62fde668b5fd3365d/invariants-and-universality/lean/preserved-codex/851-internal-law-join/README.md) leaves the existence and comparison of the fair laws open. No fair graph, representation theorem, or recovery assumption has been added here.

Representation by a Borel probability on tapes remains unresolved. The diffuse tail-law extraction, the reduction to R, the equivalence and projection to LL, the Borel-lift clauses and minimality also remain unresolved. The binary probability on Q is distinct from the required probability on tapes.

## Source custody and checks

[Direct imports and pins](pins/imports.tsv) list all 124 unchanged project prerequisites in dependency order. The 88 upstream providers at `36419e7542fe93458ffab3f7e265f7eda7aea655` and 11 exact §8.8.4 sources at `23e16ae793aa8b227dc36b84d41a2916153701fe` include `IU884Whole.lean`, Git blob `116916d8b8a31e9009a35dcdab46252a0030b864`. The additional 25 public prerequisites for the §8.5.1 alignment are at `6a69d5b640f81795292694f62fde668b5fd3365d`. All are exact shalunov/math blobs. No §8.9.2 proof is imported. Public manifests and retained provenance are under `pins/public`, with the selected source bytes flattened into `src`. Public receipt paths and hashes refer to their original trees. The new proof receipts are under `evidence`. Public prerequisites were built once as import dependencies here. The verification below credits only named checks of the new proof modules.

[New source order](evidence/source-order.tsv) covers 22 modules, 97,788 bytes and 2,178 lines, with direct imports and the exact source and compiled-object bindings. [The expanded declarations](evidence/Heads885Verified.log) and [axioms](evidence/Audit885Verified.log) cover the proof declarations and definitions. All 195 reports use only subsets of propext, Classical.choice and Quot.sound. Each new source has its own successful strict compiler receipt and separate named stock Lean kernel replay. The two inspection clients are included with their original checks. The stock checker replays the named module relative to its imports.

Lean 4.35.0 on Linux x86_64, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The original project configuration is in `pins/toolchain`. Standard Lean and Mathlib packages remain external. The nonproject imports are Lean, Mathlib.ModelTheory.Semantics and Mathlib.ModelTheory.Definability. `SHA256SUMS` covers every other regular member.

For an independent check, use the pinned toolchain and Mathlib package path. From the unpacked root create `obj`, prepend its absolute path to LEAN_PATH and change into `src`. Compile each module in the order of `pins/imports.tsv` and then `evidence/source-order.tsv`, skipping the column headings. Use the following command with the module name as N. The checker command applies to each of the 22 new modules.

```sh
lean --trust=0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "../obj/$N.olean" "$N.lean"
leanchecker -v "$N"
```

For the two inspection clients use those same Lean flags without -o, passing the source filenames in the receipts. No compiled binary is required from this workspace.
