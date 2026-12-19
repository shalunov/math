#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --after-build ]]; then
  lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
  lake build Frontier13
  exec lake env bash "$PWD/replay.sh" --after-build
fi

python3 - <<'PY'
import json, subprocess
from pathlib import Path

manifest = json.loads(Path('lake-manifest.json').read_text())
for dep in manifest['packages']:
    path = Path(manifest['packagesDir']) / dep['name']
    actual = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    if actual != dep['rev']:
        raise SystemExit(f"Dependency revision mismatch: {dep['name']}: {actual}")
PY

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
python3 verification/tools/imports13.py "$out"
lean -j1 --setup="$out/Audit13.json" Audit13.lean >"$out/axioms13.log"
python3 check_axioms13.py "$out/axioms13.log"
lean -j1 --setup="$out/Review13.json" Review13.lean
lean -j1 --setup="$out/JointReplay13.json" --run verification/tools/JointReplay13.lean "$out/JointReplay13.json"

