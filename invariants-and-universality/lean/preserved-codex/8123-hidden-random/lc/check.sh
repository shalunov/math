#!/usr/bin/env bash
# Use explicit paths to the existing Lean binary and checked warm objects.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${LEAN_BIN:?supply the absolute bin directory of the existing Lean 4.35.0 installation}"
: "${LEAN_PATH:?supply existing absolute provider and Mathlib paths}"
"$LEAN_BIN/lean" --version | cmp - lc/evidence/Lean.txt
sha256sum --quiet -c lc/evidence/Source.sha256
python3 - <<'PY'
import hashlib, os
from pathlib import Path
roots = [Path(x) for x in os.environ["LEAN_PATH"].split(":") if x]
if not all(x.is_absolute() for x in roots):
    raise SystemExit("Use absolute LEAN_PATH entries")
for line in Path("lc/evidence/Warm.sha256").read_text().splitlines():
    digest, name = line.split()
    name = name.removeprefix("build/")
    obj = next((d/name for d in roots if (d/name).is_file()), None)
    if obj is None or hashlib.sha256(obj.read_bytes()).hexdigest() != digest:
        raise SystemExit("Missing or incompatible retained object " + name)
PY
out=$(mktemp -d)
mkdir -p "$out/HiddenLC"
export LEAN_PATH="$out:$LEAN_PATH"
while read -r m; do
    "$LEAN_BIN/lean" -j2 -DwarningAsError=true -o "$out/HiddenLC/$m.olean" "HiddenLC/$m.lean"
done < lc/SourceOrder.txt
"$LEAN_BIN/lean" -j2 -DwarningAsError=true lc/Client.lean > "$out/Client.txt" 2>&1
cmp "$out/Client.txt" lc/evidence/Client.txt
mapfile -t modules < <(sed 's/^/HiddenLC./' lc/SourceOrder.txt)
LEAN_NUM_THREADS=1 "$LEAN_BIN/leanchecker" -v "${modules[@]}" > "$out/Kernel.txt" 2>&1
diff -u <(sort lc/evidence/Kernel.txt) <(sort "$out/Kernel.txt")
printf 'Retained new checks at %s\n' "$out"
