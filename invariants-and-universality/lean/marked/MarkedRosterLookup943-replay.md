# Replay: Lemma 9.4.3 — marked-roster lookup

This checks Borel enumeration by actual reals, including the countable set of whole ordered codes on each original class. The verified replay combines the unchanged published proof of `MarkedFinal` with the new endpoint in one Lean input; it is not a hosted Palomar verdict.

From the monograph’s `lean` directory, with its committed Lean 4.35.0 and Mathlib pins:

```bash
set -euo pipefail
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
source_file=marked/IUPrintedMarkedRosterLookup943Exact.lean
verified_parent=marked/MarkedFinal.lean
test "$(sha256sum "$source_file" | cut -d" " -f1)" = af0052df81815c1a6ef4840882732a6703dda650c5759ce5f6749b47cae8e40d
test "$(sha256sum "$verified_parent" | cut -d" " -f1)" = f9527835cb5d7e8ee9c4a6c6469d5dd5064f5b886251b5c01c217d82dcab8d6f
mapfile -t deps < <(awk '$0 == "MarkedFinal.lean" {exit} $0 != "EPiSmooth.lean" && $0 != "" {print}' marked/build-order.txt)
mapfile -t stock < <({ for f in "${deps[@]}"; do cat "marked/$f"; printf "\n"; done; cat "$verified_parent"; } | awk '/^(public |private )?import Mathlib[.]/ {print ($1 == "import" ? $2 : $3)}' | LC_ALL=C sort -u)
lake exe cache get "${stock[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake build "${stock[@]}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
( cd marked; for f in "${deps[@]}"; do lean --trust=0 -j1 -o "$work/${f%.lean}.olean" "$f"; done )
python3 - "$source_file" "$verified_parent" "$work/input.lean" <<'PY'
import hashlib, sys
from pathlib import Path
endpoint, parent, output = map(Path, sys.argv[1:])
prefix = b"import MarkedFinal\n"
body = endpoint.read_bytes()
assert body.startswith(prefix)
lines = parent.read_bytes().splitlines(keepends=True)
obsolete = lines[3141:3146]
assert len(obsolete) == 5 and all(line.startswith(b"#print axioms ") for line in obsolete)
joined = b"".join(lines[:3141] + lines[3146:]) + b"\n" + body[len(prefix):]
assert len(joined) == 153827
assert hashlib.sha256(joined).hexdigest() == "aeb4792e1a203d79f68da9410a1a392f959fdd817d109ba6032b1efb30332c1b"
output.write_bytes(joined)
PY
lean --stdin --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < "$work/input.lean"
```

The endpoint must report only `propext`, `Classical.choice`, and `Quot.sound`.
