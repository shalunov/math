#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --after-build ]]; then
  lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
  lake build Frontier13
  # Read Lake's environment as data. Repeated library roots can exceed
  # Linux's per-string exec limit before a child of lake env even starts.
  exec python3 - "$PWD/replay.sh" <<'PYENV'
import os, subprocess, sys

env = os.environ.copy()
for line in subprocess.check_output(["lake", "env"], text=True).splitlines():
    key, value = line.split("=", 1)
    if key in {"PATH", "LEAN_PATH", "LEAN_SRC_PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"}:
        env[key] = os.pathsep.join(dict.fromkeys(value.split(os.pathsep)))
os.execvpe("bash", ["bash", sys.argv[1], "--after-build"], env)
PYENV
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

