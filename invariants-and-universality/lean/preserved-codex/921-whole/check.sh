#!/bin/bash
source <ORIGINAL-PROOF-ROOT>/jointenv.sh
run_check () {
  local tag=$1 rc=0
  shift
  printf 'LEAN_PATH=%s %s\n' "$LEAN_PATH" "$*" > "receipts/$tag.cmd"
  "$@" > "receipts/$tag.log" 2>&1 || rc=$?
  echo "$rc" > "receipts/$tag.exit"
  if [ "$rc" -ne 0 ]; then head -c 4800 "receipts/$tag.log"; exit "$rc"; fi
}
case "$1" in
coimport) run_check coimport lean "${opts[@]}" receipts/coimport.lean ;;
compiler) sha256sum src/IU921Printed.lean > receipts/input.sha256
          run_check compiler lean "${opts[@]}" --root=src -o out/IU921Printed.olean src/IU921Printed.lean
          sha256sum -c receipts/input.sha256
          sha256sum out/IU921Printed.olean > receipts/object.sha256 ;;
kernel) sha256sum -c receipts/object.sha256
        run_check kernel leanchecker --verbose IU921Printed ;;
cone) run_check cone lean "${opts[@]}" receipts/cone.lean ;;
audit) sha256sum -c receipts/object.sha256
       run_check audit lean "${opts[@]}" receipts/audit.lean ;;
*) exit 2 ;;
esac
