#!/usr/bin/env bash
# Rebuild only this component. No concrete-client or Mathlib inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
receipt="$root/internal/evidence"
book="${FIRSTJUMP_BOOK:-$root/deps/book}"
providers="${FIRSTJUMP_PROVIDERS:-$book/invariants-and-universality/lean/preserved-codex/a43-relative-randomness/build}"
mode="${1:-all}"
case "$mode" in build|kernel|all|cold) ;; *) echo 'Use build, kernel, all or cold.' >&2; exit 2;; esac
mkdir -p logs
lean --version | cmp - "$receipt/Lean.txt"
sha256sum --quiet -c "$receipt/Sources.sha256"
if [[ "$mode" == cold ]]; then
  providers="$root/logs/internal-deps"
  python3 internal/deps.py "$book" --output "$providers"
else
  python3 internal/deps.py "$book"
fi
if [[ "$mode" != kernel ]]; then
  dest="$(mktemp -d "$root/logs/checked-XXXXXX")"
  export LEAN_PATH="$dest:$providers"
  mkdir -p "$dest/FirstJump/Coding/Internal"
  for name in /Degree /Vertex /Words /History /State /Sums /Grid /Weak /Energy /Node /Choice /Drift /Conditional /Summable /Filtration ''; do
    path=FirstJump/Coding/Internal"$name"
    echo "Checking $path"
    lean -j2 -DwarningAsError=true -o "$dest/$path.olean" "$path.lean"
  done
  lean -j2 -DwarningAsError=true internal/Receiver.lean >"$dest/Receiver.txt" ||
    { cat "$dest/Receiver.txt"; exit 1; }
  cmp "$dest/Receiver.txt" "$receipt/Receiver.txt"
  printf '%s\n' "$dest" "$providers" >logs/internal-paths
else
  mapfile -t paths <logs/internal-paths
  dest="${paths[0]}"
  providers="${paths[1]}"
  export LEAN_PATH="$dest:$providers"
fi
sed "s@  build/@  $dest/@" "$receipt/Objects.sha256" | sha256sum --quiet -c -
echo "Matching objects in $dest"
if [[ "$mode" != build ]]; then
  LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Coding.Internal >"$dest/Named.txt" 2>&1 ||
    { cat "$dest/Named.txt"; exit 1; }
  echo "Named kernel replay exit 0" >>"$dest/Named.txt"
  diff -u <(sort "$receipt/Named.txt") <(sort "$dest/Named.txt")
  lean -DwarningAsError=true --run internal/Atlas.lean "$dest" --replay >"$dest/Kernel.txt" 2>&1 ||
    { cat "$dest/Kernel.txt"; exit 1; }
  cmp "$dest/Kernel.txt" "$receipt/Kernel.txt"
  cmp "$dest/terms.tsv" "$receipt/terms.tsv"
  tail -1 "$dest/Kernel.txt"
fi
