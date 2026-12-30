#!/usr/bin/env bash
# Rebuild the private §7 provider and bind the native interval statements.
# The project build must already supply FirstJump.InternalSpec, FirstJump.Theorem
# and the RR providers. All archive and dependency checks are local.
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
model_path="$FJROOT/build:$RROOT/build"
provider="$DROOT/FirstJump-Prescribed"
receipts="$provider/seven/evidence"
sha256sum --quiet -c provider-sources.sha256
mkdir -p "$DROOT" "$FJROOT/build/FirstJump/Prescribed"
mkdir -p "$provider"
cp -a providers/FirstJump-Prescribed/. "$provider/"
(
  cd "$provider"
  sha256sum --quiet -c seven/SHA256SUMS
  sha256sum --quiet -c "$receipts/Sources.sha256"
  lean --version | cmp - "$receipts/Lean.txt"
)
(
  cd "$RROOT"
  sha256sum --quiet -c "$receipts/PublicObjects.sha256"
  # The two pinned lists are in module order. The prepared monograph
  # stores source modules under stock/ and RR/ in place of the book tree.
  paste "$receipts/Providers.sha256" "$receipts/PublicObjects.sha256" |
    awk '{ src=$4; sub(/^build\//,"",src); sub(/\.olean$/,".lean",src)
           if (src !~ /^RR\//) src="stock/" src
           print $1 "  " src }' | sha256sum --quiet -c -
)
compile_module() {
  local path="$1" search_path="$2"
  echo "$path"
  LEAN_PATH="$search_path" lean -j2 -DwarningAsError=true \
    -o "$FJROOT/build/$path.olean" "$path.lean"
}
(
  cd "$provider"
  for module in Generic Jump Determinacy Rows Model Native; do
    compile_module "FirstJump/Prescribed/$module" "$model_path"
  done
  for module in Open Halting Test Consequence Literal; do
    compile_module "FirstJump/Prescribed/$module" "$LEAN_PATH"
  done
  compile_module FirstJump/Prescribed "$LEAN_PATH"
  lean -j2 -DwarningAsError=true seven/Receiver.lean | cmp - "$receipts/Receiver.txt"
)
sha256sum --quiet -c "$receipts/Objects.sha256"
echo 'Matched all twelve provider objects and the expanded client receipt'
compile_module FirstJump/GenericBridge "$model_path"
compile_module FirstJump/OrdinaryGenericBridge "$LEAN_PATH"
sha256sum FirstJump/{GenericBridge,OrdinaryGenericBridge}.lean \
  build/FirstJump/{GenericBridge,OrdinaryGenericBridge}.olean
