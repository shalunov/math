#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
parent="$(cd .. && pwd)"
pin=770747973d3b438194ff8a0ca5c55c2ee43d281f
part=invariants-and-universality/lean/preserved-codex/a43-relative-randomness
if ! test -e "$parent/a43/env.sh"; then
  repo="$parent/deps/math"
  mkdir -p "$repo" "$parent/a43"
  git -C "$repo" init -q
  git -C "$repo" cat-file -e "$pin^{commit}" 2>/dev/null ||
    git -C "$repo" fetch -q --depth 1 https://github.com/shalunov/math.git "$pin"
  git -C "$repo" archive "$pin:$part" | tar -C "$parent/a43" -xf -
fi
mkdir -p "$parent/deps"
if ! test -x "$parent/deps/lean/bin/lean"; then
  cd "$parent/deps"
  mkdir -p lean
  curl -LfsS --retry 3 https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst -o lean.tar.zst
  echo '7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  lean.tar.zst' | sha256sum -c -
  tar -C lean --strip-components=1 --zstd -xf lean.tar.zst
  cd - >/dev/null
fi
source env.sh
lean --version | grep 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
if git -C "$parent/deps/book" cat-file -e '8460a860bba650934c176d30c69b5152e1217967^{commit}' 2>/dev/null; then
  python3 "$RROOT/prepare.py" --stock --book "$parent/deps/book"
else
  python3 "$RROOT/prepare.py" --stock
fi
bash providers.sh
bash minima.sh
bash transfer.sh
bash majorants.sh
bash coding.sh
python3 check_imports.py
