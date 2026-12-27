#!/bin/bash
set -euo pipefail
test -e check/IU13BStageFactor.olean
test ! -e check/IU13BWitnessBridge.olean
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/check:${VERIFIED_PROVIDERS:+$VERIFIED_PROVIDERS:}$LEAN_PATH"
export LEAN_SRC_PATH="$PWD/src:$PWD/prior/src:$PWD/prior/public:$PWD/prior/prior/src:$PWD/prior/prior/deps:${LEAN_SRC_PATH:-}"
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
(
  lean --version
  sha256sum -c bridge.sha256
  echo "lean ${opts[*]} -R src -o check/IU13BWitnessBridge.olean src/IU13BWitnessBridge.lean"
  lean "${opts[@]}" -R src -o check/IU13BWitnessBridge.olean src/IU13BWitnessBridge.lean
  echo "PASS IU13BWitnessBridge"
) 2>&1 | tee check/logs/bridge-strict.log
(
  echo "leanchecker -v IU13BWitnessBridge"
  leanchecker -v IU13BWitnessBridge
  echo "PASS IU13BWitnessBridge"
) 2>&1 | tee check/logs/bridge-named.log
lean "${opts[@]}" BridgeAudit.lean 2>&1 | tee check/logs/bridge-axioms.log
python3 bridge-audit.py check/logs/bridge-axioms.log | tee check/logs/bridge-audit.log
lean "${opts[@]}" --run BridgeKernelCheck.lean 2>&1 | tee check/logs/bridge-kernel.log
