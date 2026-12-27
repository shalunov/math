#!/bin/bash
set -e
cd @ORIGINAL_WORKSPACE_ROOT@/integral
. ./env
logs=$PWD/logs
cd @ORIGINAL_WORKSPACE_ROOT@/checked1636/stock
for m in "$@"; do
leanchecker -v "$m" >"$logs/$m.kernel.log" 2>&1
grep -Fx "replaying $m" "$logs/$m.kernel.log"
done
