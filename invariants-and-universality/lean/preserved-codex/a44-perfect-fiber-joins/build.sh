#!/usr/bin/env bash
# Run from a clean parent directory containing pfj/ and deps/. See README.
set -euo pipefail
export LEAN_PATH="$PWD/obj:$PWD/pfj:$PWD/deps/mathlib/.lake/build/lib/lean"
for dir in deps/mathlib/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$PWD/$dir/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=1
lean --version | grep -F '4.35.0' | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
echo '6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147  deps/mathlib/lake-manifest.json' | sha256sum -c -
python3 pfj/pin.py | diff -u pfj/receipts/mathlib.txt -
python3 pfj/stage.py
sha256sum -c pfj/public-sources.sha256
make -j"${JOBS:-2}" -f public.mk
read -ra mods <pfj/modules.txt
bash pfj/check.sh "${mods[@]}"
bash pfj/replay.sh
python3 pfj/clean.py | tee pfj/receipts/clean.txt
cd pfj
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${flags[@]}" Review.lean >receipts/statement.txt
lean "${flags[@]}" --run RootReplay.lean >receipts/root-replay.txt
tail -1 receipts/root-replay.txt
