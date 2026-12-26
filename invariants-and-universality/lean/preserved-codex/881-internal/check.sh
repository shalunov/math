#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/objects:$PWD/providers"
mkdir -p receipts objects
LEAN_REV=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(lean --githash)" = "$LEAN_REV"
lean --version >receipts/toolchain.txt
sha256sum "$(which lean)" "$(which leanchecker)" | sed 's, .*/,  ,' >>receipts/toolchain.txt
printf 'module\tpath\tgit_blob\tsource_sha256\tolean_sha256\timports\n' >source-order.tsv
while read -r mod; do
 f="src/$mod.lean"
 obj="objects/$mod.olean"
 blob=$(git hash-object "$f")
 sha=$(sha256sum "$f" | cut -d' ' -f1)
 {
 echo "module $mod"
 echo "git blob $blob"
 echo "source sha256 $sha"
 echo "lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o $obj $f"
 lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o "$obj" "$f"
 echo "compiler exit 0"
 sha256sum "$f" "$obj"
 } >"receipts/$mod.strict" 2>&1
 oh=$(sha256sum "$obj" | cut -d' ' -f1)
 {
 sha256sum "$f" "$obj"
 echo "leanchecker -v $mod"
 (cd objects && leanchecker -v "$mod")
 echo "kernel exit 0"
 sha256sum "$f" "$obj"
 } >"receipts/$mod.kernel" 2>&1
 test "$(sha256sum "$obj" | cut -d' ' -f1)" = "$oh"
 test "$(sha256sum "$f" | cut -d' ' -f1)" = "$sha"
 grep -Fxq "replaying $mod" "receipts/$mod.kernel"
 printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$mod" "$f" "$blob" "$sha" "$oh" "$(grep '^import ' "$f"|cut -d' ' -f2|paste -sd,)" >>source-order.tsv
 echo "checked $mod"
done <Modules.txt
python3 - <<'PY'
import pathlib,re
s=pathlib.Path("receipts/IU881Audit.strict").read_text()
names=pathlib.Path("Heads.txt").read_text().splitlines()
for n in names:
 e=re.search("'"+re.escape(n)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])",s)
 assert e,n
 if e[1]:assert set(e[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (n,e[1])
print("standard axioms only for", len(names), "public declarations")
PY
