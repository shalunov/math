# Section 4.10.2: internal class readers and quotient descent

[Printed proof, canonical class-map and simultaneous-pullback step](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/transfinite.tex#L2218-L2253). This is a checked component, not the full numbered theorem.

- [`readFamily`](src/IU4102ClassReaders.lean#L80-L86) constructs the graph of the entire internal ordinal family of canonical class maps by internal Separation and Replacement in the supplied membership model `IU4102.ZF V`. It uses no choice of class representatives.
- [`quotientIdentification`](src/IU4102CommonDescent.lean#L27-L51) identifies the supplied top-rank quotient presentations by one internal bijection.
- [`commonDescent`](src/IU4102CommonDescent.lean#L61-L108) descends a supplied genuinely Borel common canonization to one injective quotient map with all the cut indices. [`pullbackMeet`](src/IU4102CommonDescent.lean#L112-L125) proves the corresponding meet pullback for any internal subset with its supplied supremum, including the empty subset.

`commonDescent` retains actual `PrefixGeometry`, `Presentation`, same-carrier `Simultaneous`, an internal top row, an ordinal index and a legal constraint/kernel family. It does not produce the addressed diagram presentation or the AD canonizer. The full interval attainment and sharp optimum are not claimed here.

[PUBLIC-ORDER.tsv](PUBLIC-ORDER.tsv) lists 30 same-blob public providers verified in the native build, in original topological order; 16 are on the actual new modules' backward import graph, together with stock `Init`. The pinned public source tree is `8ef7fb3dcede0bc531c2ae39ce079999b771f1c4`. Use the exact paths and Git blobs, and build the local modules in `ClassReaders`, `CommonDescent`, `NativeAudit` order. The only local new sources are those three files.

The original native audit records all five expanded declarations and ten axiom probes, with only `propext`, `Classical.choice`, and `Quot.sound` or no axioms. The two named replay transcripts are preserved separately. No proof replay was performed in publication.

## Native check commands

Stock Lean **4.35.0** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), with `LEAN_PATH="$PWD/obj"`. The local modules compiled in the order above using:

```bash
lean -j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -R "$PWD/src" -o "$PWD/obj/$name.olean" "src/$name.lean"
leanchecker -v IU4102ClassReaders
leanchecker -v IU4102CommonDescent
leanchecker --fresh -v IU4102NativeAudit
```

[Native result manifest](NATIVE-RESULTS.tsv), [original file hashes](SHA256SUMS.native), and [complete public input pins](PUBLIC-PINS.tsv). All recorded compiler and kernel exits were zero. Compiled objects are not published.
