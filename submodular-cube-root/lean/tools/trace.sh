#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=${1:-$(sed -n 's/^Clean build directory //p' checks/build.txt)}
test -f "$root/Results.olean"
export LEAN_PATH="$root:$(lean --print-libdir)"
set -- $(awk '{gsub("/",".",$2); sub(/[.]lean$/,"",$2); print $2}' checks/compiled.sha256)
lean -t0 --run tools/Dependencies.lean "$@"
