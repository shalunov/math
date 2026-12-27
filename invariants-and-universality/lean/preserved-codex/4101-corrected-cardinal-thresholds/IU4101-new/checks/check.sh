#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export LEAN_PATH=$PWD/obj:${PRECHECKED:-$PWD/../IU4101/obj}
python3 checks/audit.py
lean -t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R checks checks/Named.lean >checks/named.log 2>&1
for c in leanchecker leanchecker-paranoid; do
  while read -r m; do
    "$c" -v "$m"
  done <changed.txt >"checks/$c.log" 2>&1
done
python3 checks/audit.py verify | tee checks/summary.log
