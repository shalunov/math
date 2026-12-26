#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
: "${LEAN_PATH:?Supply the pinned Mathlib environment and the public object directories}"
build="$(mktemp -d "$PWD/check.XXXXXXXX")"
export LEAN_PATH="$build:$LEAN_PATH"
module=IU8112ContentOfDegree
flags=(--trust=0 -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${flags[@]}" -R src -o "$build/$module.olean" "src/$module.lean"
sha256sum "src/$module.lean" "$build/$module.olean"
leanchecker --verbose "$module"
leanchecker-paranoid --verbose "$module"
lean "${flags[@]}" receipts/Audit.lean
