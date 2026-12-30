#!/usr/bin/env bash
# Rebuild only this component. The two Coding components are not invoked.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
receipt="$root/seven/evidence"
mathlib="${FIRSTJUMP_MATHLIB:-$root/deps/mathlib}"
export LEAN_PATH="$mathlib/.lake/build/lib/lean"
for path in "$mathlib"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$path/.lake/build/lib/lean"; done
mathlib_paths="$LEAN_PATH"
book="${FIRSTJUMP_BOOK:-$root/deps/book}"
providers="${FIRSTJUMP_PROVIDERS:-$book/invariants-and-universality/lean/preserved-codex/a43-relative-randomness/build}"
mode="${1:-all}"
case "$mode" in build|kernel|all|cold) ;; *) echo 'Use build, kernel, all or cold.' >&2; exit 2;; esac
mkdir -p logs
lean --version | cmp - "$receipt/Lean.txt"
sha256sum --quiet -c "$receipt/Sources.sha256"
if [[ "$mode" == cold ]]; then
  providers="$root/logs/seven-deps"
  python3 seven/deps.py "$book" --output "$providers"
else
  python3 seven/deps.py "$book"
fi
if [[ "$mode" != kernel ]]; then
  dest="$(mktemp -d "$root/logs/checked-XXXXXX")"
  export LEAN_PATH="$dest:$providers:$mathlib_paths"
  mkdir -p "$dest/FirstJump/Prescribed"
  for name in /Generic /Jump /Determinacy /Rows /Model /Native /Open /Halting /Test /Consequence /Literal ''; do
    path=FirstJump/Prescribed"$name"
    echo "Checking $path"
    case "$name" in
      /Generic|/Jump|/Determinacy|/Rows|/Model|/Native) pathvar="$dest:$providers";;
      *) pathvar="$LEAN_PATH";;
    esac
    LEAN_PATH="$pathvar" lean -j2 -DwarningAsError=true -o "$dest/$path.olean" "$path.lean"
  done
  lean -j2 -DwarningAsError=true seven/Receiver.lean >"$dest/Receiver.txt" ||
    { cat "$dest/Receiver.txt"; exit 1; }
  cmp "$dest/Receiver.txt" "$receipt/Receiver.txt"
  printf '%s\n' "$dest" "$providers" >logs/seven-paths
else
  mapfile -t paths <logs/seven-paths
  dest="${paths[0]}"
  providers="${paths[1]}"
  export LEAN_PATH="$dest:$providers:$mathlib_paths"
fi
sed "s@  build/@  $dest/@" "$receipt/Objects.sha256" | sha256sum --quiet -c -
echo "Matching objects in $dest"
if [[ "$mode" != build ]]; then
  LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Prescribed >"$dest/Named.txt" 2>&1 ||
    { cat "$dest/Named.txt"; exit 1; }
  echo "Named kernel replay exit 0" >>"$dest/Named.txt"
  diff -u <(sort "$receipt/Named.txt") <(sort "$dest/Named.txt")
  lean -DwarningAsError=true --run seven/Atlas.lean "$dest" --replay >"$dest/Kernel.txt" 2>&1 ||
    { cat "$dest/Kernel.txt"; exit 1; }
  cmp "$dest/Kernel.txt" "$receipt/Kernel.txt"
  cmp "$dest/terms.tsv" "$receipt/terms.tsv"
  tail -1 "$dest/Kernel.txt"
fi
