#!/usr/bin/env bash
set -euo pipefail
base="$(realpath "${1:?Pass the verified IU611 dependency object directory}")"
sources="$(realpath "${2:-$base}")"
cd "$(dirname "$0")"
receipt="${3:-recheck}"
mkdir "$receipt"
build="$(mktemp -d)"
export LEAN_PATH="$build:$base"
export LEAN_NUM_THREADS=1
exec > >(tee "$receipt/run.log") 2>&1
lean --version
lean --githash
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum "$(command -v lean)" "$(command -v leanchecker)"
sha256sum -c Inputs.sha256
echo 'Validating the exact 33 base module sources and their compiled objects without rebuilding them.'
python3 - "$sources" "$base" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
lines=Path('Dependency.tsv').read_text().splitlines()[1:]
assert len(lines)==33
for line in lines:
    name,source,obj=line.split()
    for path,expected in [(Path(sys.argv[1])/(name+'.lean'),source),(Path(sys.argv[2])/(name+'.olean'),obj)]:
        actual=sha256(path.read_bytes()).hexdigest()
        print(actual,path)
        assert actual==expected
PY
test "$(git hash-object "$sources/CohenModel.lean")" = cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9
printf 'module\tsource_sha256\tobject_sha256\n' > "$receipt/bindings.tsv"
while read -r m; do
  input="src/$m.lean"
  object="$build/$m.olean"
  command=(lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R src -o "$object" "$input")
  printf '%q ' "${command[@]}"
  echo
  "${command[@]}" > "$receipt/$m.compiler.log" 2>&1 || { status=$?; cat "$receipt/$m.compiler.log"; exit "$status"; }
  echo "compiler $m exit 0"
  sha256sum "$input" "$object"
  printf '%s\t%s\t%s\n' "$m" "$(sha256sum "$input" | cut -d' ' -f1)" "$(sha256sum "$object" | cut -d' ' -f1)" >> "$receipt/bindings.tsv"
  echo "LEAN_NUM_THREADS=1 leanchecker -v $m"
  leanchecker -v "$m" > "$receipt/$m.kernel.log" 2>&1 || { status=$?; cat "$receipt/$m.kernel.log"; exit "$status"; }
  cat "$receipt/$m.kernel.log"
  grep -Fxq "replaying $m" "$receipt/$m.kernel.log"
  echo "kernel $m exit 0"
done < Modules.txt
python3 - "$receipt" <<'PY'
from pathlib import Path
from collections import Counter
import re,sys
root=Path(sys.argv[1])
modules=Path('Modules.txt').read_text().splitlines()
assert modules[-1]=='IU611InnerAudit'
results=(root/'IU611InnerAudit.compiler.log').read_text()
expected=[line.split()[-1] for line in Path("src/IU611InnerAudit.lean").read_text().splitlines() if line.startswith("#print axioms ")]
allowed={'propext','Classical.choice','Quot.sound'}
pattern=r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
found=re.findall(pattern,results,re.M)
assert [name for name,values in found]==expected and len(found)==380
counts=Counter()
for name,values in found:
    used=set(values.split(', ')) if values else set()
    assert used <= allowed,(name,used)
    if name in ('IU611.L.sharpHC','IU611.L.localCode','IU611.L.modelZF','IU611.L.Shared.positive'):
        assert used==allowed,(name,used)
    counts[values or 'none']+=1
print('Strict builds and named stock kernel replays:',len(modules))
print('Axiom audits:',len(found))
for k,v in sorted(counts.items()):
    print(k,v)
print('Verified scope: canonical inner membership model, ZF, AD+, HC and kernel transfer')
print('No numbered completion: (1) to (2) remains open')
PY
