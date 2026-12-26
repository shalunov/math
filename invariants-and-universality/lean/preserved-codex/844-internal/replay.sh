#!/bin/bash
# Arguments are the pinned Mathlib checkout, stock Lake LEAN_PATH, public 842-internal directory.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(realpath "$1")"
stock="$2"
pub="$(realpath "$3")"
cd "$root"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
lean --version
test "$(git -C "$mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
echo "Mathlib $(git -C "$mathlib" rev-parse HEAD)"
sha256sum --check SOURCES.sha256
echo "0a5bfef1c3f5f6648d2c082bd46034da3b70977ae6e71a9e0e5427191e67c7c1  $pub/checks/order.tsv" | sha256sum --check
echo "0f964ecc8a04e733e668d7704f020ce93cefc8e8f7f8d71dba77dfb0c4032f8c  $pub/checks/Kernel.lean" | sha256sum --check
build="$(mktemp -d "${TMPDIR:-/tmp}/IU844.XXXXXXXX")"
export LEAN_PATH="$build:$stock"
echo "Working directory $build"
bash compile.sh "$pub" "$pub/checks/order.tsv" "$build" > "$build/donor_strict.log" 2>&1 &
pid=$!
bash compile.sh "$root/src" "$root/consumer.tsv" "$build" > "$build/consumer.log" 2>&1
wait "$pid"
cat "$build/donor_strict.log" "$build/consumer.log"
bash compile.sh "$root/src" "$root/bridge.tsv" "$build"
bash check.sh "$pub" "$build"
