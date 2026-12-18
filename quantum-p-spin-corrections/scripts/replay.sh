#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cd -- "$ROOT"
if [[ -z "${P3_MATHLIB_LEAN_PATH:-}" ]] && [[ "${P3_IN_LAKE_ENV:-0}" != 1 ]]; then
  export P3_IN_LAKE_ENV=1
  exec lake env bash "$ROOT/scripts/replay.sh" "$@"
fi
export P3_MATHLIB_LEAN_PATH="${P3_MATHLIB_LEAN_PATH:-${LEAN_PATH:-}}"
exec python3 "$ROOT/scripts/replay.py" "$@"
