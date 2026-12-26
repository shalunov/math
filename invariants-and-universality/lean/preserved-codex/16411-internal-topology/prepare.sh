#!/usr/bin/env bash
# Optional bootstrap on a fresh machine without the prechecked dependencies.
# No work is needed here when the verified public and prior oleans are available.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?math repository root}" && pwd)
out=${2:?fresh absolute build directory}
[[ "$out" = /* ]]
pin=71352c78ab42e428b256e842d20e8d7b39210fb0
cd "$repo/invariants-and-universality/lean"
test "$(git rev-parse HEAD)" = "$pin"
git diff --exit-code "$pin" -- lake-manifest.json lakefile.toml lean-toolchain
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
python3 "$here/check-closure.py" "$repo"
mkdir "$out"
mkdir "$out/src" "$out/obj"
if ! test -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib; then lake exe cache get; fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
env -u LEAN_PATH lake env printenv LEAN_PATH > "$out/path"
export LEAN_PATH="$out/obj:$(cat "$out/path")"
while IFS=$'\t' read -r mod stage path blob sha size deps; do
  [[ "$stage" == public || "$stage" == prior ]] || continue
  [[ "$mod" =~ ^[A-Za-z_][A-Za-z0-9_.]*$ && "$path" == *.lean && "$path" != *..* ]]
  file="${mod//.//}.lean"
  mkdir -p "$out/src/$(dirname "$file")" "$out/obj/$(dirname "$file")"
  if [[ "$stage" == public ]]; then
    git show "$pin:$path" > "$out/src/$file"
  else
    cp "$here/$path" "$out/src/$file"
  fi
  echo "$sha  $out/src/$file" | sha256sum -c -
  test "$(git hash-object "$out/src/$file")" = "$blob"
  (cd "$out/src" && lean --trust=0 -j1 -o "$out/obj/${file%.lean}.olean" "$file")
done < "$here/closure.tsv"
