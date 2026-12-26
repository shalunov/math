# The analytic idealistic obstruction, §2.5.2

[Least-Supports.tex, lines 1034–1076](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L1034-L1076) gives the definition and the corollary labelled `ls:cmr45-6`. The TeX Git blob is `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`.

[`LS.IdealPrime.Transport251.printed_252`](src/IU252AnalyticObstruction.lean#L9-L24) rules out a Borel reduction of E₁ to any analytic idealistic equivalence relation F on a Polish space Y. As in §2.5.1, Y is in Lean's `Type` universe. No Borelness of F or of its classes is assumed.

* The singleton column consists of rows of binary sequences. The source relation compares entire rows at all sufficiently large indices.
* `Idealistic F` includes analyticity, a proper σ-ideal on each class, the countable chain condition for relatively Borel positive sets, and the section test. For every Borel B in Y², the set of y for which Bᵧ intersected with [y] is small must be Borel. [The scope log](receipts/scope-axioms.log) expands these definitions.
* The conclusion rules out every measurable f satisfying the equivalence in both directions. No field or primeness premise remains.

## Proof and imports

A hypothetical reduction f is a Borel homomorphism. [§2.5.1](https://github.com/shalunov/math/blob/b53f967dde8f88b74d9da29236791f3a9c5bd68e/invariants-and-universality/lean/preserved-codex/251/src/IU251IdealPrime.lean#L27-L33) supplies a full self-reducing copy g on which f maps into the class of some y. Thus f ∘ g would be a reduction pointwise F-equivalent to the constant y. The constant map would itself be a Borel reduction, contradicting the [unchanged conditional receiver](https://github.com/shalunov/math/blob/b53f967dde8f88b74d9da29236791f3a9c5bd68e/invariants-and-universality/lean/preserved-codex/251/src/EventualEquality.lean#L60-L66). Its required one-column field comes from [`oneField`](https://github.com/shalunov/math/blob/b53f967dde8f88b74d9da29236791f3a9c5bd68e/invariants-and-universality/lean/preserved-codex/251/src/EventualEquality251.lean#L7-L9) with the same §2.5.4 specialization used in §2.5.1.

The only new proof module imports `IU251IdealPrime`. In [source order](source-order.tsv), the first 75 entries resolve from the root of `shalunov/math` at `b53f967dde8f88b74d9da29236791f3a9c5bd68e`. Their names, direct imports and hashes agree with the [upstream table](https://github.com/shalunov/math/blob/b53f967dde8f88b74d9da29236791f3a9c5bd68e/invariants-and-universality/lean/preserved-codex/251/source-order.tsv) at Git blob `5f5cc492bbe3ceaf75fb89c910d10eded2d0d049`. The final entry is relative to this directory. The strict receipt records the original 75-row upstream table as `source-order.tsv` (SHA-256 `f7971e287123f60824927fe1c49f8b896b254a776f066751c7bb83759a7a74e4`). The bundled 76-row table expands the public paths and adds the new entry. [Import checks](receipts/imports.log) and [hash checks](receipts/import-hashes.log) cover all upstream modules. All 75 compiled object hashes matched.

## Verification

Lean v4.35.0, x86_64 Linux, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

[Strict compilation](receipts/strict.log), [named stock kernel check](receipts/kernel.log) and [scope and axioms](receipts/scope-axioms.log) each exited zero. The kernel check targets the new module in its import environment. The endpoint depends on exactly `propext`, `Classical.choice`, and `Quot.sound`.

To check in a clean directory, make the pinned Mathlib build available and set `LEAN_PATH` to its absolute Lake search path. Set `MATH_REPO` to the pinned source checkout and run from this directory with Lean on PATH.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
mkdir -p deps out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
strict=(lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
while IFS=$'\t' read -r module role path blob hash imports object; do
  if [[ "$role" == new ]]; then
    directory=src
  else
    directory=deps
    cp "$MATH_REPO/$path" "deps/$module.lean"
  fi
  test "$(git hash-object "$directory/$module.lean")" = "$blob"
  echo "$hash  $directory/$module.lean" | sha256sum -c -
  (cd "$directory" && "${strict[@]}" -o "../out/$module.olean" "$module.lean")
  echo "$object  out/$module.olean" | sha256sum -c -
done < <(tail -n +2 source-order.tsv)
LEAN_NUM_THREADS=2 leanchecker --verbose IU252AnalyticObstruction
"${strict[@]}" Audit.lean
```
