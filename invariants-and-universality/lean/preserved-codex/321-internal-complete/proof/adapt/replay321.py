"""Check the new §3.2.1 modules against the pinned import objects; run from archive root."""
import csv, hashlib, os, pathlib, re, shutil, subprocess
P = pathlib.Path
A = P('adapt')
V = A/'checked'
R = A/'receipt'
V.mkdir(exist_ok=True)
(R/'checks').mkdir(exist_ok=True, parents=True)
def sha(p):
    return hashlib.sha256(P(p).read_bytes()).hexdigest()
def blob(p):
    data=P(p).read_bytes()
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def tsv(p):
    return list(csv.DictReader(P(p).read_text().splitlines(), delimiter='\t'))
def imports(p):
    return re.findall(r'^import +(\S+)', p.read_text(), re.M)
def call(path,*cmd):
    p=subprocess.run(cmd,capture_output=True,text=True)
    out=p.stdout+p.stderr
    log='CMD '+' '.join(map(str,cmd))+'\n'+out+'\nEXIT '+str(p.returncode)+'\n'
    (R/path).write_text(log)
    if p.returncode: raise RuntimeError(log)
    return out
for s in P('SHA256SUMS').read_text().splitlines():
    h,f=s.split('  ',1)
    assert h==sha(f), f
os.environ['LEAN_PATH']=os.pathsep.join(str(f.resolve()) for f in [V,A/'obj',P('obj')])
ver=call('compiler.log','lean','--version')
assert all(t in ver for t in ['4.35.0','x86_64-unknown-linux-gnu','eb6cafb7290e8bd5f2937522d8d804f58f02bafc'])
for s in P('receipt/toolchain.sha256').read_text().splitlines():
    h,f=s.split('  ',1)
    assert sha(shutil.which(f))==h,f
base={r['module']:r for r in tsv('receipt/pins.tsv')+tsv('receipt/source-order.tsv')}
pins=tsv('adapt/original/public-order.tsv')
old={r['module']:r for r in pins}
prior=tsv('receipt/source-order.tsv')
objs=R/'used.tsv'
lines=['module\tsource\tgit_blob\tsha256\timports\tobject\tobject_sha256\torigin']
seen={'Lean'}
for r in pins+prior:
    n=r['module']
    f=A/'public'/(n+'.lean') if n in old else P(r['path'])
    o=(P('obj') if n in base else A/'obj')/(n+'.olean')
    assert set(imports(f))<=seen and ','.join(imports(f))==r['imports'],n
    assert n not in seen and not (V/o.name).exists(),n
    if n in old: assert r['blob']==blob(f),n
    if n in base: assert base[n]['olean_sha256']==sha(o) and base[n]['source_sha256']==sha(f),n
    if n not in base and objs.exists():
        assert sha(o)==next(t['object_sha256'] for t in tsv(objs) if t['module']==n),n
    seen.add(n)
    lines.append('\t'.join(map(str,[n,f,blob(f),sha(f),r['imports'],o,sha(o),r.get('commit','original-CE321') ])))
objs.write_text('\n'.join(lines)+'\n')
modules={f.stem:f for f in (A/'src').glob('*.lean')}
order=[]
def need(n):
    if n in seen or n in order:return
    for m in imports(modules[n]):need(m)
    order.append(n)
need('CECanonical321')
assert set(order)==set(modules)
flags=['-t0','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
header=['module','path','imports','git_blob','source_sha256','olean_sha256','compiler_log_sha256','kernel_log_sha256']
out=R/'source-order.tsv'
out.write_text('\t'.join(header)+'\n')
def check(n,f,root):
    s=sha(f)
    o=V/(n+'.olean')
    log='checks/'+n+'.build'
    replay='checks/'+n+'.kernel'
    res=call(log,'lean',*flags,'-R',root,'-o',o,f)
    oh=sha(o)
    kern=call(replay,'leanchecker','-v',n)
    assert 'replaying '+n in kern and oh==sha(o) and s==sha(f),n
    with out.open('a') as file:
        file.write('\t'.join(map(str,[n,f,','.join(imports(f)),blob(f),s,oh,sha(R/log),sha(R/replay)]))+'\n')
    print(n,'strict and kernel OK',flush=True)
    return res
names=[]
for n in order:
    f=modules[n]
    txt=f.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|opaque|partial|sorryAx|native_decide|implemented_by)\b',txt),n
    for name in re.findall(r'^theorem +(\S+)',txt,re.M):
        names.append(('CE321.' if name in ['eqcanon_internal','ordinal_projection_311'] else 'CE321.Bridge.')+name)
    check(n,f,A/'src')
audit=A/'Audit321.lean'
up=['IU311Internal.native_ordinal_owner','IU311Internal.internal_ordinal_3_1_1','CE321.eqcanon_internal_of_ordinal_projection']
defs=['IU311Internal.'+n for n in ['OrdinalOnly','Ordinal311','Family','OrdinalAnswers','Copy','BorelLift','EqualShape','Pad','Ranges']]
defs+=['CE321.'+n for n in ['Conclusion','Forward','Converse','FiniteRules','Copy','Binary','OrdinalProjection','Well','Sigma','BorelLift','Tuple','Small','System','OriginalRule','Bridge.Stable','Bridge.mask']]
text='import CECanonical321\nset_option pp.universes true\n'
text+=''.join('#check '+n+'\n' for n in up+names)
text+=''.join('#print '+n+'\n' for n in defs)
text+=''.join('#print axioms '+n+'\n' for n in names+up)
audit.write_text(text)
res=check('Audit321',audit,A)
deps=re.findall(r"depends on axioms: \[([^\]]*)\]",res)
pure=res.count('does not depend on any axioms')
assert len(deps)+pure==len(names)+len(up),(len(deps),pure,len(names))
axioms={re.sub(r'\.\{[^}]*\}$','',x.strip()) for dep in deps for x in dep.split(',')}
assert axioms<={'propext','Classical.choice','Quot.sound'},axioms
summary=f'{len(pins)} public modules and {len(prior)} original CE321 modules consumed. {len(order)} new proof modules and one audit. All strict compiles and separate named kernel replays exited 0.\n{len(names)} new named theorems and {len(up)} imported declarations audited. Observed axioms {sorted(axioms)}.\nCE321.eqcanon_internal proves the internal ZF+AD reading. No ordinary ZFC work in this package.\n'
(R/'status.txt').write_text(summary)
print(summary)
