## 3. Original strict compiler and imported-check receipts

`receipts/version.stdout`

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

`receipts/mathlib.stdout`

```text
56a005855ea17e0b0958f73ec801ae140b0a1679
```

`receipts/run.log`, lines 94–109

```text
cwd [original local path omitted]
$ lean -t0 -DwarningAsError=true -j2 -o build/IU491EffectiveSeparation.olean IU491EffectiveSeparation.lean
exit 0 elapsed 4.091 s stdout receipts/compile.stdout (0 bytes) stderr receipts/compile.stderr (0 bytes)
sha256 f32b3f012f1ed69c0401858d3af2255b498206ebe555ddc7816a531262b47ecc bytes 1190680 [original local path omitted]/IU491EffectiveSeparation.olean
cwd [original local path omitted]
$ lean -t0 -DwarningAsError=true -j2 --deps checks/ImportedHeads.lean
exit 0 elapsed 0.067 s stdout receipts/imported_dependencies.stdout (172 bytes) stderr receipts/imported_dependencies.stderr (0 bytes)
cwd [original local path omitted]
$ lean -t0 -DwarningAsError=true -j2 checks/ImportedHeads.lean
exit 0 elapsed 2.377 s stdout receipts/heads.stdout (20956 bytes) stderr receipts/heads.stderr (0 bytes)
cwd [original local path omitted]
$ lean -t0 -DwarningAsError=true -j2 checks/Syntax.lean
exit 0 elapsed 1.966 s stdout receipts/syntax.stdout (0 bytes) stderr receipts/syntax.stderr (0 bytes)
cwd [original local path omitted]
$ lean -t0 -DwarningAsError=true -j2 checks/Axioms.lean
exit 0 elapsed 2.106 s stdout receipts/axioms.stdout (1317 bytes) stderr receipts/axioms.stderr (0 bytes)
```

`receipts/imported_dependencies.stdout`

```text
[original local path omitted]/Init.olean
[original local path omitted]/Init.olean
[original local path omitted]/IU491EffectiveSeparation.olean
```

The saved `compile.stdout` and `compile.stderr` are both empty.
