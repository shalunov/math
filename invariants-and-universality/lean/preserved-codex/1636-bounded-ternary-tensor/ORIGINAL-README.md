# The exponent-three binary tensor on the §16.3.6 product

The scoped endpoint is [IU.Model1636.Hosts.Ternary.successive_ternary](src/IU1636TernaryTensor.lean#L75). The theorem assumes the original `GroundGCH`. It applies the public `Binary.successive_bounded` once and extends that model on its own `PosetRO (Pair F e)`, with the same ladder and W-name. The old model is retained as `Ternary.Model.previous`. The arithmetic, guessing, semigroup results, decoder and the earlier exponent-two host remain in that model.

## What is proved

[The new model](src/IU1636TernaryTensor.lean#L48) gives a single `IU1645.TensorName A (Fin 2) lam` at λ = ℵ₂. For every condition p, every guest satisfying `TensorName.Laws p` and the three public `GroupName.exponent p 3` bounds embeds into this host on p itself. The theorem also gives the dense-witness form. All group maps preserve the unit and multiplication and preserve and reflect equality on every Boolean subcondition. The tensor diagram commutes there. All three host groups have exponent dividing three.

Two problems have `IU1645.Problem.Exact 1`. In `tensorsThree` both guests and hosts are all the bounded tensors T₂[3]. In `boundedProblem` the hosts additionally have the verified chart presentation. Each minimum includes the one-host cover, exclusion of every shorter list and the value on every positive condition. The same new ternary host cannot embed into the earlier exponent-two host on any positive piece. The previous order-three obstruction `Binary.no_unrestricted` and size obstruction `Binary.size_gate` are used unchanged.

The full §16.3.6, unrestricted integral tensors, the other variety and Borel rows, and external consistency transfer remain outside this result. In particular no closure of the bounded rows under changes of exponent is asserted.

## Proof and presentation

* [Sections](src/TernarySections1636.lean) normalize names to the group unit outside their condition. [Basis](src/TernaryBasis1636.lean) tests the entire predecessor span. Both possible nonzero leading coefficients are treated in the independence argument. [Embedding](src/TernaryEmbedding1636.lean) chooses Boolean partitions of coordinates and glues the images, including preservation and reflection on arbitrary smaller pieces.
* [Inputs](src/TernaryInputs1636.lean) are finite formal sums over tagged pairs of real labels. The tags give a projection proving independence. [Digits](src/TernaryDigits1636.lean) are three disjoint Boolean pieces with join top. [Streams](src/TernaryStreams1636.lean) and [Output](src/TernaryOutput1636.lean) present all streams of these digits by canonical Cantor codes. [Columns](src/TernaryColumns1636.lean) assigns the indicator of each finite cylinder as a ternary coefficient. Both signs survive isolation on a subcondition.
* [Host](src/TernaryHost1636.lean) extends a single square decoder bilinearly. [Axes](src/TernaryAxes1636.lean) and [Universality](src/TernaryUniversal1636.lean) prove equality on arbitrary mixed inputs by additivity, starting from the retained generators. The coefficient field is `ZMod 3` throughout. The public two-variable syntax and geometric chart tests are independent of the coefficient field.
* The input charts are countably many Borel subsets of finite products of Cantor space. Each index records the least separating rectangles and a nonzero ternary coefficient at each rectangle. [Coverage](src/TernaryChartCover1636.lean) and [Unique coordinates](src/TernaryChartUnique1636.lean) check the bijections locally, including the coefficients. Inversion changes each sign. [Balance](src/TernaryBalance1636.lean) tests sums of signed occurrences of equal labels modulo three. [Addition](src/TernaryAddition1636.lean) covers the input group law by countably many Borel pieces on each of which the output coordinates are specified projections.
* [Borel maps](src/TernaryBorel1636.lean) verifies the canonical stream domain and digit operations. [Map](src/TernaryMap1636.lean) verifies the signed finite sum of the square decoder on chart coordinates. [Presentation](src/TernaryPresentation1636.lean) collects these facts and the W-name realizations of all Boolean Borel tests. The original Fσ assertion concerns the decoder bit tests. The chart formulas require only Borel measurability.

## Public inputs

The exact [printed theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3390-L3413) have the source revision `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`. The whole file is Git blob `3405598aa5649ec089a6998847d2ebdaf4b58f4c` and SHA-256 `3118fea61b1a720120e929f19cc34d9c648efa93a2412ccbaee0079eb77fda4f`. The bounded tensor definition appears at lines 508–513. The Borel equivalence and bounded construction appear at lines 2515–2534 and 2560–2566.

The repository for all selectors is `shalunov/math`. Read [imports.tsv](imports.tsv), [revisions.tsv](revisions.tsv) and [bindings.tsv](bindings.tsv) in the same order. Each module has a repository path, revision, Git blob, source SHA-256 and checked object SHA-256. The inherited 551 public selectors (including the checker AuditReceivers in the retained manifest) retain commit `8d34d2becf0b68072f8eb133f99b943511be3470`. The 18 internal-host and 20 bounded-binary proof modules are taken from commit `96bf4fb66e475191591f1e49dc3e75e42d60847f`. Their local source bytes were checked against the public Git blobs. No prior proof is redeveloped or replayed by this verification.

| Public reference | Git blob |
|---|---|
| [IU1636Internal.lean](https://github.com/shalunov/math/blob/96bf4fb66e475191591f1e49dc3e75e42d60847f/invariants-and-universality/lean/preserved-codex/1636-internal-hosts/src/IU1636Internal.lean) | `f820c14a43f9a8493cdf2c1f9760cae9e5d499fd` |
| [IU1636NamedTensor.lean](https://github.com/shalunov/math/blob/96bf4fb66e475191591f1e49dc3e75e42d60847f/invariants-and-universality/lean/preserved-codex/1636-bounded-binary-tensor/src/IU1636NamedTensor.lean) | `725fb587de8f1f6fdbf14053e3db16b5ef3022db` |
| [UnrestrictedType.lean](https://github.com/shalunov/math/blob/96bf4fb66e475191591f1e49dc3e75e42d60847f/invariants-and-universality/lean/preserved-codex/1636-bounded-binary-tensor/scope/UnrestrictedType.lean) | `b6fcdcf1c8b880f9acd1d2a46ca616566bf195c4` |

The last reference is only the scope check for the open integral case. No theorem in the new sources assumes that type.

## Verification

[Direct imports](direct-imports.tsv) lists the direct edges of the new files. The toolchain is Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The stock dependency files are unchanged. [order.txt](order.txt) lists the 20 proof modules. [sources.tsv](sources.tsv) also fixes the separate audit. [verify.py](verify.py) checks selectors and previously checked object hashes, compiles just the new delta in an isolated tree, and runs independent named kernel replays. It requires the pinned public objects and stock dependencies. No compiled objects are distributed. Repeated `--objects` paths are accepted.

```sh
sha256sum -c SHA256SUMS
python3 verify.py /path/to/8d34d2b --recent /path/to/96bf4fb --objects /path/to/checked/public/objects --stock-path "$STOCK_LEAN_PATH"
```

[Verification table](verification.tsv) and [checks.json](receipts/checks.json) report each command and exit. [AuditTernary1636.log](receipts/AuditTernary1636.log) prints the endpoint, scope, main axiom reports and the per-declaration audit. [Axiom table](receipts/axioms.tsv) lists all 365 declarations and their dependencies among `propext`, `Classical.choice`, `Quot.sound`.
