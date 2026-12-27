#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/clean:$LEAN_PATH"
cd src
m=AuditOrdinary1794
lean -j2 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "../clean/$m.olean" "$m.lean" > "../verified/$m.log" 2>&1
leanchecker --verbose "$m" > "../verified/$m.kernel" 2>&1
grep -Fxq "replaying $m" "../verified/$m.kernel"
printf '%s\t0\t0\n' "$m" > ../verified/audit-status.tsv
