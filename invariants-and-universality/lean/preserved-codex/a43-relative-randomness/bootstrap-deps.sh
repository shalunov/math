#!/usr/bin/env bash
# Initialize the pinned public dependencies in a clean sibling directory.
set -euo pipefail
cd "$(dirname "$0")"
RDIR="$(pwd)"
mkdir -p ../deps
(
 cd ../deps
 test ! -e book && test ! -e mathlib && test ! -e lean || { echo 'Use existing local dependencies or a clean directory.'; exit 1; }
 curl -LfsS --retry 3 https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst -o lean.tar.zst
 curl -LfsS --retry 3 https://codeload.github.com/leanprover-community/mathlib4/tar.gz/56a005855ea17e0b0958f73ec801ae140b0a1679 -o lib.tgz
 echo '7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  lean.tar.zst' | sha256sum -c
 echo '0b7e30024f363b0a29af119780d720430aa625bad56897faff91a9fcb9e0bdec  lib.tgz' | sha256sum -c
 mkdir lean mathlib
 tar -C lean --strip-components=1 --zstd -xf lean.tar.zst
 tar -C mathlib --strip-components=1 -xzf lib.tgz
 cd mathlib
 python3 - <<'PY'
from pathlib import Path
import json, subprocess
for p in json.load(open('lake-manifest.json'))['packages']:
    assert p['type']=='git'
    d=Path('.lake/packages')/p['name']
    d.mkdir(parents=True)
    for args in [['init','-q'],['remote','add','origin',p['url']],['fetch','--depth','1','origin',p['rev']],['checkout','--detach','FETCH_HEAD']]:
        subprocess.run(['git',*args],cwd=d,check=True)
PY
)
source env.sh
(cd "$DROOT/mathlib"; lake exe cache get $(cat "$RROOT/imports"))
