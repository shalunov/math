#!/usr/bin/env bash
set -euo pipefail
test "$#" -ge 8
base=$(realpath "$1")
bo=$(realpath "$2")
inner=$(realpath "$3")
io=$(realpath "$4")
third=$(realpath "$5")
to=$(realpath "$6")
po=$(realpath "$7")
pub=$(realpath "$8")
cd "$(dirname "$0")"
receipt="${9:-recheck}"
mkdir "$receipt"
build=$(mktemp -d)
export LEAN_PATH="$build:$pub:$to:$po:$io:$bo" LEAN_NUM_THREADS=1
exec > >(tee "$receipt/run.log") 2>&1
lean --version
lean --githash
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum "$(command -v lean)" "$(command -v leanchecker)"
printf 'LEAN_PATH=%s\n' "$LEAN_PATH"
sha256sum -c Inputs.sha256
python3 check-bindings.py "$base" "$bo" "$inner" "$io" "$third" "$to" "$po" "$pub"
printf 'module\tsource_sha256\tobject_sha256\n' > "$receipt/bindings.tsv"
while read -r m; do
  input="$m.lean"
  object="$build/$m.olean"
  command=(lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$object" "$input")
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
python3 - "$receipt" <<'PY' | tee "$receipt/axioms.log"
from pathlib import Path
from collections import Counter
import re,sys
root=Path(sys.argv[1])
modules=Path('Modules.txt').read_text().splitlines()
assert modules[-1]=='IU611MartinAudit' and len(modules)==27
for m in modules:
    if m!=modules[-1]: assert (root/(m+'.compiler.log')).read_bytes()==b''
    assert re.findall('^replaying (.*)$',(root/(m+'.kernel.log')).read_text(),re.M)==[m]
results=(root/'IU611MartinAudit.compiler.log').read_text()
expected=[line.split()[-1] for line in Path("IU611MartinAudit.lean").read_text().splitlines() if line.startswith("#print axioms ")]
allowed={'propext','Classical.choice','Quot.sound'}
pattern=r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
found=re.findall(pattern,results,re.M)
assert [name for name,values in found]==expected and len(found)==len(set(expected))==279
actual=[]
for m in modules[:-1]:
    prefix='IU611.Martin.'
    for ln in Path(m+'.lean').read_text().splitlines():
        if ln=='namespace Uniform':prefix='IU611.Martin.Uniform.'
        if ln=='end Uniform':prefix='IU611.Martin.'
        match=re.match(r'^(theorem|def|abbrev) (\S+)',ln)
        if match:actual.append(prefix+match[2])
assert len(actual)==262 and expected[:262]==actual
counts=Counter()
heads={'IU611.Martin.'+m for m in 'countableMeet noDescending representedQuotient chosenIndex caseITransfer codedAlternative languageResult'.split()}
assert heads.issubset(expected)
for name,values in found:
    used=set(values.split(', ')) if values else set()
    assert used <= allowed,(name,used)
    if name in heads: assert used==allowed,(name,used)
    counts[values or 'none']+=1
    print(name,values or 'none')
print('Strict builds and named stock kernel replays',len(modules))
print('Axiom audits',len(found),'including',len(actual),'new declarations')
for k,v in sorted(counts.items()): print(k,v)
print('Case I component. Case II and countable relative OD coverage remain open.')
PY
