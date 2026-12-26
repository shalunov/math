#!/usr/bin/env bash
# Invoke once per mode after building to a new directory with verify.sh.
set -euo pipefail
unset LEAN_PATH
export LEAN_NUM_THREADS=1
out=$(realpath "$1")
mode="$2"
set -x
date -u
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum kernel.sh inputs.sha256 Inventory.lean "$out.objects"
sha256sum --quiet --check inputs.sha256
sha256sum --quiet --check "$out.objects"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
case "$mode" in
  named)
    mapfile -t modules < <(sed -ne 's#^src/\(.*\)\.lean$#\1#p' order.txt)
    time leanchecker --verbose "${modules[@]}" GH LeanPool IUGHClosedDominationA11 IUGHForestBandsA11 IUGHForestBandsA11Countable
    ;;
  fresh)
    time leanchecker --fresh --verbose AuditA11
    ;;
  inventory)
    time lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --run Inventory.lean
    ;;
  *) exit 64 ;;
esac
sha256sum --quiet --check "$out.objects"
sha256sum --quiet --check inputs.sha256
date -u
echo "KERNEL_OK $mode"
