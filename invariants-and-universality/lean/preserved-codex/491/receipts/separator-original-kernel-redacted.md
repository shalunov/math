## 5. Original kernel and export receipts

`receipts/run.log`, lines 122–148. The whole saved log is 12,011 bytes with SHA-256 `525f1560572d1a7c652ec5ed3553d1b0e6664029a9283f68912bd1de39184f4a`.

```text
cwd [original local path omitted]
$ leanchecker -v IU491EffectiveSeparation
exit 0 elapsed 3.331 s stdout receipts/replay.stdout (35 bytes) stderr receipts/replay.stderr (0 bytes)
cwd [original local path omitted]
$ leanexport IU491EffectiveSeparation -- InvariantsUniversality.JP491EffectiveSeparation.decodeAddr_computable InvariantsUniversality.JP491EffectiveSeparation.separatorCode_computable InvariantsUniversality.JP491EffectiveSeparation.separator_wf InvariantsUniversality.JP491EffectiveSeparation.separator_spec InvariantsUniversality.JP491EffectiveSeparation.complementary_code InvariantsUniversality.JP491EffectiveSeparation.denote_union InvariantsUniversality.JP491EffectiveSeparation.denote_compl InvariantsUniversality.JP491EffectiveSeparation.denote_cylinder InvariantsUniversality.JP491EffectiveSeparation.local_spec propext Classical.choice Quot.sound Quot Quot.ind Quot.mk Quot.lift
exit 0 elapsed 4.815 s stdout build/IU491EffectiveSeparation.ndjson (23562931 bytes) stderr receipts/export.stderr (0 bytes)
sha256 a1eb9460f926dc9290051a0cd6f63f652ae9d59ff170d822d2d9690750631df6 bytes 23562931 [original local path omitted]
PASS export contains 9 requested theorem roots including local_spec
Axioms in exported declaration closure: Classical.choice, Quot.sound, propext
cwd [original local path omitted]
$ lean4lean --import build/IU491EffectiveSeparation.ndjson
exit 0 elapsed 4.628 s stdout receipts/lean4lean_export.stdout (26 bytes) stderr receipts/lean4lean_export.stderr (0 bytes)
PASS lean4lean checked 5363 declarations
cwd [original local path omitted]
$ nanoda_bin build/nanoda.json
exit 0 elapsed 1.341 s stdout receipts/nanoda_bin_export.stdout (0 bytes) stderr receipts/nanoda_bin_export.stderr (0 bytes)
PASS nanoda_bin 
cwd [original local path omitted]
$ leanchecker-paranoid --from-export build/IU491EffectiveSeparation.ndjson
exit 0 elapsed 4.844 s stdout receipts/leanchecker-paranoid_export.stdout (41 bytes) stderr receipts/leanchecker-paranoid_export.stderr (0 bytes)
PASS leanchecker-paranoid Lean default kernel accepts the solution
cwd [original local path omitted]
$ leanchecker --from-export build/IU491EffectiveSeparation.ndjson
exit 0 elapsed 3.864 s stdout receipts/leanchecker_export.stdout (41 bytes) stderr receipts/leanchecker_export.stderr (0 bytes)
PASS leanchecker Lean default kernel accepts the solution
2026-12-26T03:00:05.149429+00:00
PASS all checks
```

### Original individual kernel output streams

`receipts/replay.stdout`

```text
replaying IU491EffectiveSeparation
```

`receipts/lean4lean_export.stdout`

```text
checked 5363 declarations
```

`receipts/nanoda_bin_export.stdout` is empty, zero bytes.

`receipts/leanchecker-paranoid_export.stdout`

```text
Lean default kernel accepts the solution
```

`receipts/leanchecker_export.stdout`

```text
Lean default kernel accepts the solution
```

All corresponding saved stderr streams are empty. The export itself remains present at its original path, with 23,562,931 bytes and SHA-256 `a1eb9460f926dc9290051a0cd6f63f652ae9d59ff170d822d2d9690750631df6`.

**End of custody readback.** All quoted check results are from the pre-existing saved receipts. No verification commands were rerun.