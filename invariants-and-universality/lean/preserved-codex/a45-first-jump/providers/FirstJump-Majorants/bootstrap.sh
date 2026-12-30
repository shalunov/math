#!/usr/bin/env bash
# Optional private, project-local Linux bootstrap. The only network requests
# are for public Lean, pinned Mathlib sources, dependencies and cache objects.
set -euo pipefail
source "$(dirname "$0")/env.sh"
mkdir -p "$DEPS"
cd "$DEPS"
if [[ ! -x lean-4.35.0-linux/bin/lean ]]; then
  curl -fsSL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst |
    tar --zstd -x
fi
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
rev=56a005855ea17e0b0958f73ec801ae140b0a1679
if [[ ! -d mathlib ]]; then
  curl -fsSL --retry 3 "https://codeload.github.com/leanprover-community/mathlib4/tar.gz/$rev" | tar xz
  mv "mathlib4-$rev" mathlib
fi
cd mathlib
test "$(sha256sum lake-manifest.json | cut -d' ' -f1)" = "$(cat "$ROOT/mathlib-manifest.sha256")"
if [[ -f .lake/build/lib/lean/Mathlib.olean ]]; then
  echo "Reusing populated Mathlib cache in $PWD"
  exit 0
fi
python3 - <<'PY'
import json, pathlib, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = pathlib.Path(".lake/packages") / p["name"]
    if (d / p["configFile"]).is_file():
        continue
    d.mkdir(parents=True, exist_ok=True)
    url = p["url"].replace("https://github.com/", "https://codeload.github.com/") + "/tar.gz/" + p["rev"]
    with subprocess.Popen(["curl", "-fsSL", "--retry", "3", url], stdout=subprocess.PIPE) as r:
        subprocess.run(["tar", "xz", "-C", str(d), "--strip-components=1"], stdin=r.stdout, check=True)
        if r.wait():
            raise SystemExit("failed fetching " + p["name"])
PY
# The unmodified Cache modules have only one external compile dependency.
# Run the front end in the interpreter to work with source tarballs.
export LEAN_PATH="$PWD/.cachetool"
export LEAN_SRC_PATH="$PWD"
export MATHLIB_CACHE_DIR="$DEPS/lcache"
for p in .lake/packages/*; do export LEAN_SRC_PATH="$LEAN_SRC_PATH:$PWD/$p"; done
mkdir -p .cachetool/{Batteries/Tactic,Cache/Upload}
lean -R .lake/packages/batteries -o .cachetool/Batteries/Tactic/OpenPrivate.olean \
  .lake/packages/batteries/Batteries/Tactic/OpenPrivate.lean
python3 - <<'PY'
import re, pathlib, subprocess
seen = set()
def compile_cache(t):
    if t in seen:
        return
    seen.add(t)
    f = pathlib.Path(t.replace('.', '/') + '.lean')
    for dep in re.findall(r'^(?:public )?import (Cache\.[\w.]+)', f.read_text(), re.M):
        compile_cache(dep)
    subprocess.check_call(['lean', '-o', '.cachetool/' + str(f.with_suffix('.olean')), str(f)])
compile_cache('Cache.Main')
PY
sed '/^module$/d; s/^public //; /^section$/d' Cache/Main.lean > .cachetool/Main.lean
lean --run .cachetool/Main.lean --repo=leanprover-community/mathlib4 get
