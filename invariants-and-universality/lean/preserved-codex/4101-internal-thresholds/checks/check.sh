#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export LEAN_PATH=$PWD/obj
python3 checks/audit.py
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R checks checks/Named.lean >checks/named.log 2>&1
mapfile -t modules <changed.txt
for checker in leanchecker leanchecker-paranoid; do
  for name in "${modules[@]}"; do
    "$checker" -v "$name"
  done >"checks/$checker.log" 2>&1
done
python3 checks/audit.py verify
