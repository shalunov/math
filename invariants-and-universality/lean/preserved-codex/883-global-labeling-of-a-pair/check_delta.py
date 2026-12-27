"""Check the new source chain against exact, already compiled providers.
Use from the extracted delta with stock Lean 4.35.0 on PATH. The argument
is the existing iu883 workspace. The original receipts are never replaced.
"""
from pathlib import Path
import hashlib, os, re, shlex, subprocess, sys

def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()
root = Path(sys.argv[1]).resolve()
record = '--record' in sys.argv[2:]
dest = Path('receipts' if record else 'replay')
out = Path('checked' if record else 'replay-objects')
pins = Path('pins')
for src, dst in [('base-bindings.tsv','receipts/bindings.tsv'),
                 ('causal-bindings.tsv','causal/receipts/bindings.tsv'),
                 ('public.tsv','imports/required.tsv'), ('revision','imports/revision')]:
    assert (pins/src).read_bytes() == (root/dst).read_bytes(), dst
assert (pins/'revision').read_text().strip() == '6942d50582e4eff0cf241a90741c523e02d4bcdc'
seen = {'Init','Lean'}
base = {}
for prefix, name in [('', 'base-bindings.tsv'), ('causal', 'causal-bindings.tsv')]:
    for row in (pins/name).read_text().splitlines()[1:]:
        m, f, n, b, h, o, _ = row.split('\t')
        s = (root/prefix/f).read_bytes()
        assert (str(len(s)),blob(s),sha(s)) == (n,b,h),m
        folder = 'causal/checked' if prefix else 'o' if f.startswith('public/') else 'objects'
        assert sha((root/folder/(m+'.olean')).read_bytes()) == o, (m,'object mismatch')
        assert m not in seen
        seen.add(m)
        base[m] = o
assert len(base) == 72
dest.mkdir(exist_ok=False)
out.mkdir(exist_ok=False)
os.environ['LEAN_PATH'] = os.pathsep.join(str(x) for x in
    (root/'o',root/'objects',root/'causal/checked',out.resolve()))

def run(log,cmd):
    with (dest/(log+'.log')).open('a') as f:
        print('$ '+shlex.join(cmd),file=f,flush=True)
        status = subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
        print('exit',status,file=f)
    if status: sys.exit(status)

run('toolchain',['lean','--version'])
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in (dest/'toolchain.log').read_text()
with (dest/'inputs.log').open('w') as f:
    print('frozen source and object checks passed',len(base),file=f)
    for name in ['base-bindings.tsv','causal-bindings.tsv','public.tsv','revision']:
        print(name,'sha256',sha((pins/name).read_bytes()),file=f)
    for m in ['IU883Obstruction','IU883PrefixDock']:
        print(m+'.olean sha256',base[m],file=f)
    print('LEAN_PATH',os.environ['LEAN_PATH'],file=f)

mods = Path('modules.txt').read_text().splitlines()
assert len(mods) == 15 and set(mods) == {p.stem for p in Path('src').glob('*.lean')}
previous = 'IU883PrefixDock'
names = []
flags = ['lean','-j2','-t0','-DwarningAsError=true']
with (dest/'bindings.tsv').open('w') as f:
    print('module\tfile\tbytes\tgit_blob\tsha256\tolean_sha256\tdirect_imports',file=f)
    for m in mods:
        p = Path('src')/(m+'.lean')
        s = p.read_bytes()
        imports = re.findall(r'^import (\w+)$',s.decode(),re.M)
        assert imports == [previous] and previous in seen and m not in seen, m
        assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|implemented_by|partial)\b',s.decode())
        names += ['IU883.Global.'+t for t in re.findall(
            r'^(?:theorem|def|abbrev|structure|inductive) ([\w.]+)',s.decode(),re.M)]
        o = out/(m+'.olean')
        print('strict',m,flush=True)
        run('strict',flags+['-R','src','-o',str(o),str(p)])
        print(m,p,len(s),blob(s),sha(s),sha(o.read_bytes()),previous,sep='\t',file=f,flush=True)
        seen.add(m)
        previous = m
for m in mods:
    print('kernel',m,flush=True)
    run('kernel',['leanchecker','-v',m])
assert all(('replaying '+m+'\nexit 0') in (dest/'kernel.log').read_text() for m in mods)
run('head',flags+['Head.lean'])
run('axioms',flags+['Axioms.lean'])
assert names == re.findall(r'^#print axioms (\S+)',Path('Axioms.lean').read_text(),re.M)
assert len(set(names)) == len(names) == 175
a = (dest/'axioms.log').read_text()
for name in names:
    m = re.search("'"+re.escape(name)+"' depends on axioms: \\[(.*?)\\]",a,re.S)
    if not m:
        assert "'"+name+"' does not depend on any axioms" in a,name
    else:
        assert set(x.strip() for x in m.group(1).split(',')) <= {'propext','Classical.choice','Quot.sound'},name
print(len(names),'declarations with standard axioms only')
