# Recorded verification for §3.7.1

The producer used Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The three input modules in [the source order](source-order.tsv) were prepared before compiling the seven new modules. They were outside the new targeted kernel replay and 105-constant audit. The source bytes match the original producer patch (26,291 bytes, SHA-256 `61bb78aa48b4e3b883cdf14e07e5553b1ce4c2c25af5c54a3b0e8256d980c454`) and are listed in [SHA256SUMS](SHA256SUMS).

## Compiler

The producer ran `lean --trust=0 -j1 -DwarningAsError=true --root=marked -o "$out/$m.olean" marked/$m.lean` in its original layout, with `$m` set to each name below and the checked inputs on its import path. The output location is shown as `$out`.

```text
IULevel        EXIT 0
IUSplit        EXIT 0
IUTruncate     EXIT 0
IUCategory     EXIT 0
IUResample     EXIT 0
IUDiagram      EXIT 0
IUShaniDiagram EXIT 0
```

## Separate targeted kernel replay

The reported command was `leanchecker --verbose IULevel IUSplit IUTruncate IUCategory IUResample IUDiagram IUShaniDiagram`.

```text
replaying IUShaniDiagram
replaying IUDiagram
replaying IUResample
replaying IUCategory
replaying IUTruncate
replaying IUSplit
replaying IULevel
EXIT 0
```

## Axiom audit

The producer used `lean --trust=0 -j1 -DwarningAsError=true --stdin` with `Lean.collectAxioms`, covering public, generated and private constants of the seven new modules.

```text
CHECKED IULevel 24
CHECKED IUSplit 20
CHECKED IUTruncate 10
CHECKED IUCategory 13
CHECKED IUResample 21
CHECKED IUDiagram 12
CHECKED IUShaniDiagram 5
```

All 105 constants passed the allowlist. The reported named endpoint output was:

```text
'InvariantsUniversality.ShaniFilter.noAgreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.diagram' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.heightTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 0
```

The outputs above are the original terminal's reported receipts tied to these exact sources. They are not a new replay performed for publication or a copy of the full workspace logs.
