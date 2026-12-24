# Replay: Theorem 8.6.1 — determination by finite marginals

This source-only release reconstructs the full printed theorem. The theorem explicitly takes determinacy and the represented probability marginals as hypotheses. The verification is a Lean source replay, not a Palomar review.

From the monograph's `lean` directory, use the checked-in Lake manifest with Lean 4.35.0 (Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Exact source SHA-256: `ad23c0bde85c0888cf7c12738395c043ea781e6d0da1994b75474b9788910629`.

```bash
source_file=verified/post-halfway/IUPrintedFiniteMarginals861Exact.lean
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
mapfile -t stock < <(awk '/^import Mathlib[.]/ {print $2}' "$source_file" | LC_ALL=C sort -u)
lake exe cache get "${stock[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake env lean --stdin --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < "$source_file"
```

Both author and independent strict replays exited successfully and reported only `propext`, `Classical.choice`, and `Quot.sound` for the printed endpoint. Both emitted the same 3,993-byte stdout, SHA-256 `20bdad209d79d902dd9b409628db7c52ee006766511070501395018443b5a4d9`, and empty stderr.
