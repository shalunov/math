## 4. Original producer verification receipts

These results belong to the original completed proof run. This custody turn performed no compilation, kernel replay or axiom audit.

Native release Lean 4.35.0, Linux x86-64, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

The original executable SHA-256 values were:

```text
bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38  toolchain/bin/lean
12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6  toolchain/bin/leanchecker
7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350  toolchain/lib/lean/libInit_shared.so
efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4  toolchain/lib/lean/libleanshared.so
691bf49d9e542a15808fad9d1f8c5df45860166f77efa57961b5335e65a3a0ed  toolchain/lib/lean/libleanshared_1.so
141cbfdb3bc2016cd68e0bebc2e5494818213b462ed985afa6d975d4872fb8ec  toolchain/lib/lean/libleanshared_2.so
```

The recorded strict compiler command for each new module was:

```text
lean --trust=0 -j1 -DwarningAsError=true --root=src -o finalobj/M.olean src/M.lean
```

| Module | Strict compiler exit | Targeted kernel result | Audited constants |
|---|---:|---|---:|
| IUCountable | 0 | Passed | 8 |
| IUGraph | 0 | Passed | 23 |
| IUAnalyticBP | 0 | Passed | 7 |
| IUIsoBP | 0 | Passed | 2 |
| IURows | 0 | Passed | 31 |
| IUConstancy | 0 | Passed | 9 |
| IUFactor | 0 | Passed | 6 |
| IUTagged | 0 | Passed | 8 |
| IUPrintLevel | 0 | Passed | 5 |
| IURecovery | 0 | Passed | 38 |
| IUTagBorel | 0 | Passed | 23 |
| IUTagClass | 0 | Passed | 57 |
| IULargest | 0 | Passed | 8 |
| **Total** | **13 exits 0** | **13 modules, joint exit 0** | **225** |

### Original separate stock kernel receipt

```text
+ leanchecker --verbose IUCountable IUGraph IUAnalyticBP IUIsoBP IURows IUConstancy IUFactor IUTagged IUPrintLevel IURecovery IUTagBorel IUTagClass IULargest
replaying IULargest
replaying IUTagClass
replaying IUTagBorel
replaying IURecovery
replaying IUPrintLevel
replaying IUTagged
replaying IUFactor
replaying IUConstancy
replaying IURows
replaying IUIsoBP
replaying IUAnalyticBP
replaying IUGraph
replaying IUCountable
EXIT 0
```

The producer used `LEAN_NUM_THREADS=2` for this command.

### Original audit command receipt

```text
lean --trust=0 -j1 -DwarningAsError=true --stdin <receipts/closure.lean >receipts/closure.txt EXIT 0
lean --trust=0 -j1 -DwarningAsError=true --stdin <receipts/axiom-audit.lean >receipts/axiom-audit.txt EXIT 0
lean --trust=0 -j1 -DwarningAsError=true --stdin <receipts/named.lean >receipts/named.txt EXIT 0
lean --trust=0 -j1 -DwarningAsError=true --stdin <receipts/scope.lean >receipts/scope.txt EXIT 0
```

The original `Lean.collectAxioms` audit confirmed trust level 0 and checked every kernel declaration in the 13 new modules' `ModuleData.constNames`, including generated and private declarations. All 225 passed the allowlist of `propext`, `Classical.choice` and `Quot.sound`. The separate `#print axioms` run covered 82 public names.

The principal endpoint reports were:

```text
'InvariantsUniversality.ShaniFilter.largestReverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.commonDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.largestClassifiableObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'InvariantsUniversality.ShaniFilter.factorSignature' depends on axioms: [propext, Classical.choice, Quot.sound]
'InvariantsUniversality.ShaniFilter.largestTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
```
