#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build" LEAN_NUM_THREADS=1
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/FirstJump-Internal-Estimates
cp -a providers/FirstJump-Internal-Estimates/. deps/FirstJump-Internal-Estimates/
mkdir -p build/FirstJump/Internal/Estimates build/model-providers
cd deps/FirstJump-Internal-Estimates
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT"/FirstJump-Internal-Estimates/{public-sources,public}.sha256)
(cd "$FJROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Internal-Estimates/upstream-objects.sha256")
python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, re, subprocess
from pathlib import Path
root='FirstJump/Internal/Estimates'
mods=[root+'/'+n for n in Path('modules').read_text().splitlines()]+[root]
edges={}
for f in mods:
    edges[f]={n.replace('.', '/') for n in re.findall(r'(?m)^import (FirstJump\.Internal\.Estimates\.[.\w]+)', Path(f+'.lean').read_text())}
def check(f):
    obj=Path(os.environ['FJROOT']) / 'build' / (f+'.olean')
    subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(obj),f+'.lean'], check=True)
    print(f,flush=True)
done=set()
running={}
with ThreadPoolExecutor(max_workers=3) as pool:
    while len(done)<len(mods):
        for f in mods:
            if f not in done and f not in running.values() and edges[f]<=done:
                running[pool.submit(check,f)]=f
        if not running:
            raise ValueError('Unresolved estimate imports')
        for k in wait(running,return_when=FIRST_COMPLETED).done:
            k.result()
            done.add(running.pop(k))
PY
(cd "$FJROOT/build";sha256sum --quiet -c "$DROOT/FirstJump-Internal-Estimates/receipts/objects.sha256")
lean -j2 -DwarningAsError=true ReceiverCheck.lean >"$FJROOT/build/model-providers/EstimatesCheck.txt"
cmp receipts/client.log "$FJROOT/build/model-providers/EstimatesCheck.txt"
lean -j2 -DwarningAsError=true EstimatesCheck.lean >"$FJROOT/build/model-providers/EstimatesNames.txt"
cmp receipts/named.log "$FJROOT/build/model-providers/EstimatesNames.txt"
