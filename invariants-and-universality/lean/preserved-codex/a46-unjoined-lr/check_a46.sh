#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
PACKAGE="$PWD"
: "${FJROOT:?Set FJROOT to the already checked A.4.5 integration workspace}"
: "${MARTINLR_ROOT:?Set MARTINLR_ROOT to the retained checked A.4.6 workspace containing build/MartinLR}"
FJROOT="$(cd "$FJROOT" && pwd)"
MARTINLR_ROOT="$(cd "$MARTINLR_ROOT" && pwd)"
LEAN="$FJROOT/deps/lean/bin/lean"
test -x "$LEAN"
export LEAN_PATH="$MARTINLR_ROOT/build:$FJROOT/build:$FJROOT/upstream/build"
export LEAN_NUM_THREADS=1
sha256sum --quiet -c evidence/Source.sha256
(cd "$MARTINLR_ROOT"; sha256sum --quiet -c "$PACKAGE/evidence/Retained-objects.sha256")
(cd "$FJROOT"; sha256sum --quiet -c "$PACKAGE/evidence/A46Public.sha256")
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$LEAN" -j2 -DwarningAsError=true A46TransferClient.lean >"$tmp/A46Transfer.txt"
cmp evidence/A46Transfer.txt "$tmp/A46Transfer.txt"
"$LEAN" -j2 -DwarningAsError=true A46Client.lean >"$tmp/A46.txt"
cmp evidence/A46.txt "$tmp/A46.txt"
echo "A.4.6 retained-object named client checks passed; no imported module rebuilt."
