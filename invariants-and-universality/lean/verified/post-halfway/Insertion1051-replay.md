# Replay: Theorem 10.5.1 — insertion of one potential

From the monograph’s `lean` directory, use the checked-in Lake manifest with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. This is a Lean source replay, not a Palomar review.

Exact source SHA-256: `20e60bf6d6beabce71484dd3175c4e415e87d11eecce35c032c0b5d16abed80b`.

```bash
source_file=verified/post-halfway/IUPrintedInsertionOfOnePotential1051.lean
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
mapfile -t stock < <(awk '/^(public |private )?import Mathlib[.]/ {print ($1 == "import" ? $2 : $3)}' "$source_file" | LC_ALL=C sort -u)
lake exe cache get "${stock[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake build "${stock[@]}"
lake env lean --stdin --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < "$source_file"
```

An accepted replay exits zero and reports only `propext`, `Classical.choice`, and `Quot.sound` for `InvariantsAndUniversality.Insertion1051.printed_10_5_1_insertion_of_one_potential`.
