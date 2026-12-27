#!/bin/bash
set -euo pipefail
: "${LEAN_PATH:?}" "${LEAN_SRC_PATH:?}"
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
sha256sum -c sources.sha256 >logs/sources.log
lean "${opts[@]}" --run Fresh.lean 2>&1 | tee logs/fresh.log &
pid=$!
lean "${opts[@]}" Audit.lean 2>&1 | tee logs/audit.log
python3 axioms.py logs/audit.log | tee logs/axioms.log
wait "$pid"
