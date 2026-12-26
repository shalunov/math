#!/usr/bin/env bash
set -euo pipefail
# Run after the complete target is built on the pinned Lean 4.35.0/Mathlib.
# Run directly from the Lean project root, not inside `lake env`.
here=$(cd "$(dirname "$0")" && pwd)
# A bare `lake env` prints its environment without exec'ing a child.
# The replay loads compiled modules only; never pass Lake's source path to exec.
unset LEAN_SRC_PATH
lake_env=$(lake env)
lean_path_found=false
while IFS='=' read -r name value; do
  case "$name" in
    LEAN_PATH)
      export LEAN_PATH="$value"
      lean_path_found=true
      ;;
    PATH|LD_LIBRARY_PATH|DYLD_LIBRARY_PATH)
      export "$name=$value"
      ;;
  esac
done < <(printf '%s\n' "$lake_env")
if [[ "$lean_path_found" != true ]]; then
  printf '%s\n' 'Lake did not report LEAN_PATH; run from the built Lean project.' >&2
  exit 1
fi
unset lake_env name value
lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
export LEAN_NUM_THREADS=1
exec lean -j1 --run "$here/EACIndependentReplay43.lean" EACSurfaceExistence16 EAC.surface_exponential_algebraic_closedness
