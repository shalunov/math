#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
case "${1:-endpoint}" in
  reduction|endpoint) mode=${1:-endpoint} ;;
  *) exit 2 ;;
esac
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
python3 - <<'PY'
import json, pathlib, subprocess
manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
for dep in manifest["packages"]:
    package = pathlib.Path(manifest["packagesDir"]) / dep["name"]
    actual = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"], text=True).strip()
    if actual != dep["rev"]:
        raise SystemExit(f"Incorrect revision for {dep['name']}: {actual}")
PY
export LEAN_PATH
LEAN_PATH=$(lake env | sed -n 's/^LEAN_PATH=//p')
test -n "$LEAN_PATH"
unset LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
exec lean -j1 --run verification/curve-density/Replay.lean "$mode"
