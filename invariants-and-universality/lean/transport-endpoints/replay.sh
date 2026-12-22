#!/usr/bin/env bash
# Stock, read-only prerequisite source replay. Build lanes separately.
set -euo pipefail
self="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mode="${1:-all}"
profile="${2:-cold}"
case "$mode" in
  all) bash "$0" measurable-tests "$profile"; bash "$0" one-target "$profile"; exit ;;
  measurable-tests | one-target) ;;
  *) printf 'usage: %s [all|measurable-tests|one-target] [cold|warm]\n' "$0" >&2; exit 2 ;;
esac
case "$profile" in cold|warm) ;; *) echo "Expected cold or warm" >&2; exit 2;; esac
if [[ "$profile" == warm ]]; then
  : "${IU_PUBLIC_LEAN_PATH:?Warm replay requires exact pinned compiled public ancestors}"
fi
: "${MATHLIB435:?Supply existing built Mathlib at the committed pin}"
pub="${IU_PUBLIC_SOURCE_ROOT:-$self/..}"
lean="${LEAN435:-lean}"
test "$("$lean" --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git -C "$MATHLIB435" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test -d "$MATHLIB435/.lake/build/lib/lean/Mathlib"
(cd -- "$self"; sha256sum -c SHA256SUMS)
python3 - "$self/upstream.tsv" "$pub" "$mode" <<'PY'
import hashlib
import sys
from pathlib import Path
lock, src, mode = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
count = 0
for line in lock.read_text().splitlines():
    lane, mod, relative, sha256, git_sha = line.split("\t")
    if lane != mode:
        continue
    contents = (src / relative).read_bytes()
    assert hashlib.sha256(contents).hexdigest() == sha256, relative
    git_bytes = ("blob " + str(len(contents)) + "\0").encode() + contents
    assert hashlib.sha1(git_bytes).hexdigest() == git_sha, relative
    count += 1
assert count == {"measurable-tests": 72, "one-target": 55}[mode]
print(f"{mode}: verified {count} pinned public source blobs")
PY
out="$(mktemp -d "${IU_BUILD_TMP:-${TMPDIR:-/tmp}}/iu-transport-endpoints.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/src" "$out/obj"
unset LEAN_SRC_PATH
export LEAN_PATH="$out/obj:$MATHLIB435/.lake/build/lib/lean"
for p in "$MATHLIB435"/.lake/packages/*; do
  if [[ -d "$p/.lake/build/lib/lean" ]]; then LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; fi
done
if [[ "$profile" == warm ]]; then LEAN_PATH="$out/obj:$IU_PUBLIC_LEAN_PATH:$LEAN_PATH"; fi
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
compile() {
  local source="$1" base="$2" module="${3//./\/}"
  printf 'Checking %s/%s\n' "$mode" "$source"
  mkdir -p "$out/obj/$(dirname -- "$module")"
  "$lean" "${flags[@]}" -R "$base" -o "$out/obj/$module.olean" "$source"
}
if [[ "$profile" == cold ]]; then
  while IFS=$'\t' read -r lane module file sha256 git_sha; do
    [[ "$lane" == "$mode" ]] || continue
    # Compile the exact additive replacement later, never shadow an object loaded in this build.
    [[ "$module" != E0CompactConverse ]] || continue
    compile "$pub/$file" "$pub/${file%%/*}" "$module"
  done < "$self/upstream.tsv"
fi
if [[ "$mode" == measurable-tests ]]; then
  python3 - "$pub/transport/E0CompactConverse.lean" "$self/$mode/E0OpenRotationAppend.inc" "$out/src/E0CompactConverse.lean" <<'PY'
import sys
from pathlib import Path
source, part, dest = map(Path,sys.argv[1:])
raw = source.read_bytes()
tail = b"\nend InvariantsUniversality.Transport.E0CompactConverse\n"
assert raw.endswith(tail)
dest.write_bytes(raw[:-len(tail)] + part.read_bytes() + tail)
PY
  cp "$self/$mode/"*.lean "$out/src/"
  compile "$out/src/E0CompactConverse.lean" "$out/src" E0CompactConverse
  compile "$out/src/BorelTests.lean" "$out/src" BorelTests
  audit=BorelTestsReplay
else
  cp "$self/$mode/"*.lean "$out/src/"
  cat "$self/$mode/OneTargetBase.lean.txt" "$self/$mode/OneTargetAppend.inc" > "$out/src/OneTarget.lean"
  for module in ConditionalRead OneTarget OneTargetCompletion OneTargetFairCantor; do
    compile "$out/src/$module.lean" "$out/src" "$module"
  done
  audit=OneTargetAxioms
fi
"$lean" "${flags[@]}" -R "$out/src" "$out/src/$audit.lean" | tee "$out/receipt.txt"
python3 - "$out/receipt.txt" <<'PY'
import re
import sys
from pathlib import Path
records = re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]",Path(sys.argv[1]).read_text(),re.M)
assert len(records) == 13, "wrong number of theorem axiom receipts"
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(a.strip() for a in s.split(",")) == allowed for _,s in records), "unexpected theorem axioms"
PY
