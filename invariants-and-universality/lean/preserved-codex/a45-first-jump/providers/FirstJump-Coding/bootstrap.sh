#!/usr/bin/env bash
# Optional cold setup, using the public A.4.3 recipe and only its required stock closure.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
mkdir -p deps
cd deps
if [[ -e lean || -e mathlib || -e book ]]; then
    echo 'Use a clean deps directory or set FIRSTJUMP_DEPS and FIRSTJUMP_RR and run replay.sh.' >&2
    exit 1
fi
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
cd "$root/deps"
git init -q book
git -C book fetch -q --depth 1 https://github.com/shalunov/math.git 770747973d3b438194ff8a0ca5c55c2ee43d281f
git -C book checkout -q --detach FETCH_HEAD
cd "$root"
source env.sh
(
  cd "$DROOT/mathlib"
  lake exe cache get $(cat "$RROOT/imports") Mathlib.MeasureTheory.Function.L2Space \
    Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp
)
cd "$RROOT"
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
book=Path('../../../..')
for row in Path('stock.tsv').read_text().splitlines():
    module,path,digest=row.split('\t')
    assert path.startswith('../deps/book/')
    source=book/path.removeprefix('../deps/book/')
    data=source.read_bytes()
    if sha256(data).hexdigest()!=digest:
        raise SystemExit(f'pinned stock source mismatch for {module}')
    dest=Path('stock')/(module.replace('.','/')+'.lean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
PY
mkdir -p logs build
make -j"${JOBS:-3}" -f StrictStock.mk build/IUYuFiniteArithmetic.olean
sha256sum --quiet -c "$root/evidence/Providers.sha256"
