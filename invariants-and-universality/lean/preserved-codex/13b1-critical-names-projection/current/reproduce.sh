#!/bin/bash
set -euo pipefail
: "${PREVIOUS_ARCHIVE:?}" "${LEAN_PATH:?}" "${LEAN_SRC_PATH:?}"
export LEAN_PATH="$PWD/check:$LEAN_PATH"
export LEAN_SRC_PATH="$PWD/src:$LEAN_SRC_PATH"
export LEAN_NUM_THREADS=2
sha256sum -c MANIFEST.sha256
lean --version
bash strict.sh modules clean
bash verify.sh
lean -t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Boundary.lean >logs/diagnostic.log
python3 identity.py
python3 tie.py
