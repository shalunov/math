#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ $# -ne 0 ]]; then
  echo "For historical replay options use the 4.33.1 checkout described in README.md" >&2
  exit 2
fi
exec python3 scripts/replay.py
