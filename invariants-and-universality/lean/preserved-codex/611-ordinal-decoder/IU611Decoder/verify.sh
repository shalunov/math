#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "${1:?IU611 package}")
bo=$(realpath "${2:?IU611 object directory}")
inner=$(realpath "${3:?IU611Inner package}")
io=$(realpath "${4:?IU611Inner object directory}")
po=$(realpath "${5:?Public object directory}")
cd "$(dirname "$0")"
receipt="${6:-recheck}"
mkdir "$receipt"
build=$(mktemp -d)
export LEAN_PATH="$build:$po:$io:$bo" LEAN_NUM_THREADS=1
exec > >(tee "$receipt/run.log") 2>&1
lean --version
lean --githash
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum "$(command -v lean)" "$(command -v leanchecker)"
sha256sum -c Inputs.sha256
(cd "$base" && sha256sum --quiet -c Manifest.sha256)
(cd "$inner" && sha256sum --quiet -c Manifest.sha256)
python3 check-bindings.py "$base" "$bo" "$inner" "$io" "$po"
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
assert modules[-1]=='IU611DecoderAudit' and len(modules)==44
results=(root/'IU611DecoderAudit.compiler.log').read_text()
expected=[line.split()[-1] for line in Path("IU611DecoderAudit.lean").read_text().splitlines() if line.startswith("#print axioms ")]
allowed={'propext','Classical.choice','Quot.sound'}
pattern=r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
found=re.findall(pattern,results,re.M)
assert [name for name,values in found]==expected and len(found)==392
counts=Counter()
for name,values in found:
    used=set(values.split(', ')) if values else set()
    assert used <= allowed,(name,used)
    if name in ('IU611.L.counterexampleAnalysis','IU611.L.languageObstructions','IU611.L.injectionOD','IU611.L.ordinalDecoding'):
        assert used==allowed,(name,used)
    counts[values or 'none']+=1
    print(name,values or 'none')
print('Strict builds and named stock kernel replays',len(modules))
print('Axiom audits',len(found))
for k,v in sorted(counts.items()):
    print(k,v)
print('No numbered completion. The two internal alternatives remain to be ruled out.')
PY
