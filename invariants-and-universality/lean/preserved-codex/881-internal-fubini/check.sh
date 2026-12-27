#!/bin/bash
set -euo pipefail
umask 077
test "$#" = 8 || { echo "Usage: $0 823-src 823-objects 881-src 881-objects shift-src shift-objects 821-src 821-objects"; exit 2; }
mkdir -p run/objects run/receipts
test -z "$(ls -A run/objects)"
export LEAN_PATH="$PWD/run/objects:$(realpath "$8"):$(realpath "$6"):$(realpath "$4"):$(realpath "$2")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
{
 lean --version; lean --githash
 sha256sum "$(which lean)" "$(which leanchecker)" | sed 's, .*/,  ,'
} >run/receipts/toolchain.txt
python3 verify-inputs.py "$@" >run/inputs.tsv
cmp Dependencies.tsv run/inputs.tsv
printf 'module\tpath\tgit_blob\tsource_sha256\tolean_sha256\timports\n' >run/source-order.tsv
while read -r m; do
 f="src/$m.lean"; o="run/objects/$m.olean"
 b=$(git hash-object "$f")
 s=$(sha256sum "$f" | cut -d' ' -f1)
 {
   echo "module $m"
   echo "git blob $b"
   echo "source sha256 $s"
   sha256sum run/inputs.tsv
   echo "lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o $o $f"
   lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o "$o" "$f"
   echo "compiler exit 0"
   sha256sum "$f" "$o"
 } > "run/receipts/$m.strict" 2>&1
 oh=$(sha256sum "$o" | cut -d' ' -f1)
 {
   sha256sum "$f" "$o" run/inputs.tsv
   echo "leanchecker -v $m"
   (cd run/objects && leanchecker -v "$m")
   echo "kernel exit 0"
   sha256sum "$f" "$o"
 } > "run/receipts/$m.kernel" 2>&1
 grep -Fxq "replaying $m" "run/receipts/$m.kernel"
 test "$(grep -c '^replaying ' "run/receipts/$m.kernel")" = 1
 test "$(sha256sum "$o" | cut -d' ' -f1)" = "$oh"
 test "$(sha256sum "$f" | cut -d' ' -f1)" = "$s"
 printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$m" "$f" "$b" "$s" "$oh" "$(grep '^import ' "$f"|cut -d' ' -f2|paste -sd,)" >>run/source-order.tsv
 echo "checked $m"
done <Modules.txt
python3 verify-inputs.py "$@" | cmp - run/inputs.tsv
python3 - <<'PY'
import pathlib,re,csv,hashlib
P=pathlib.Path
s=P('run/receipts/IU881FreezeAudit.strict').read_text()
names=P('Heads.txt').read_text().splitlines()
seen={r['module'] for r in csv.DictReader(P('run/inputs.tsv').open(),delimiter='\t')}
actual=[]
for r in csv.DictReader(P('run/source-order.tsv').open(),delimiter='\t'):
    assert set(r['imports'].split(','))<=seen
    seen.add(r['module'])
    f=P(r['path'])
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r['source_sha256']
    assert hashlib.sha256(P('run/objects/'+r['module']+'.olean').read_bytes()).hexdigest()==r['olean_sha256']
    actual.extend('IU881.Freeze.'+n for n in re.findall(r'^(?:theorem|def) ([^\s]+)',f.read_text(),re.M))
assert len(names)==487
assert names==actual and len(set(names))==len(names)
with P('run/receipts/named-axioms.txt').open('w') as dest:
    for n in names:
        e=re.search("'"+re.escape(n)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])",s)
        assert e,n
        if e[1]:assert set(e[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (n,e[1])
        print(e[0],file=dest)
        assert re.search(r"^"+re.escape(n)+r"(?:\.\{u\})?\s",s,re.M),n
print('standard axioms only for',len(names),'new public declarations')
print('upstream source and object pins unchanged through all checks')
PY
