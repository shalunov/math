#!/usr/bin/env bash
# Recheck in a clean build directory. All source dependencies are read-only.
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mode="${1:-all}"
case "$mode" in build|kernel|all) ;; *) echo 'Use build, kernel or all.' >&2; exit 2;; esac
mkdir -p logs
lean --version | cmp - evidence/Lean.txt
(cd "$RROOT"; sha256sum --quiet -c "$CROOT/evidence/Providers.sha256")
if [[ "$mode" != kernel ]]; then
  dest="$(mktemp -d "$CROOT/logs/build-XXXXXX")"
  export LEAN_PATH="$dest:${LEAN_PATH#*:}"
  mkdir -p "$dest/FirstJump/Coding"
  for name in /Hilbert /Analytic /Schedule /Vertex /Fresh /Condition /Tapes /Degree '' /Client; do
    path=FirstJump/Coding"$name"
    echo "Checking $path"
    lean -j2 -DwarningAsError=true -o "$dest/$path.olean" "$path.lean" >logs/last.txt ||
      { cat logs/last.txt; exit 1; }
  done
  cmp logs/last.txt evidence/Client.txt
  sed "s@  build/@  $dest/@" evidence/Objects.sha256 | sha256sum --quiet -c -
  printf '%s\n' "$dest" >logs/build-path
  printf 'Clean build and matching olean hashes in %s\n' "$dest"
else
  dest="$(cat logs/build-path)"
  export LEAN_PATH="$dest:${LEAN_PATH#*:}"
  sed "s@  build/@  $dest/@" evidence/Objects.sha256 | sha256sum --quiet -c -
fi
if [[ "$mode" != build ]]; then
  LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Coding >logs/Named.txt 2>&1 ||
    { cat logs/Named.txt; exit 1; }
  echo "Named kernel replay exit 0" >>logs/Named.txt
  diff -u <(sort evidence/Named.txt) <(sort logs/Named.txt)
  lean -DwarningAsError=true --run CodingAtlas.lean logs --replay >logs/Kernel.txt 2>&1 ||
    { cat logs/Kernel.txt; exit 1; }
  cmp logs/Kernel.txt evidence/Kernel.txt
  cmp logs/terms.tsv evidence/terms.tsv
  tail -1 logs/Kernel.txt
fi
