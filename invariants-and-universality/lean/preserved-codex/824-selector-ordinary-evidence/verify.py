"""Check only the new modules against the original retained objects."""
from pathlib import Path as P
import os, sys, hashlib, json, subprocess, re, shutil
base=P(__file__).resolve().parent
src=base/'src'
old=base.parent/'clean'
b=P('{original-workspace-root}/scratch/brief')
assert len(sys.argv)==2
output=base/sys.argv[1]
obj=output/'obj'
log=output/'receipts'
obj.mkdir(parents=True)
log.mkdir()
env=dict(os.environ,LEAN_PATH=f'{obj}:{old}/obj:{b}/obj',LEAN_NUM_THREADS='1')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(args,name):
    p=subprocess.run(args,text=True,capture_output=True,env=env)
    (log/name).write_text('LEAN_PATH='+env['LEAN_PATH']+'\n$ '+repr(args)+'\n'+p.stdout+p.stderr+'\nexit '+str(p.returncode)+'\n')
    if p.returncode!=0:
        print(name,(p.stdout+p.stderr)[-1400:],flush=True)
    p.check_returncode()
    return p.stdout
prev=old/'receipts/manifest.json'
assert sha(prev)=='2fc8f9ab3789f7c12255c735c258b7c9c3d8ce0c0d174f0455376ee4eccc22ad'
before=run([sys.executable,str(base/'warm.py')],'warm-start.log')
assert before==(base/'receipts/warm-before.txt').read_text()
v=run(['lean','--version'],'version.txt').strip()
assert v==json.loads(prev.read_text())['lean']
root=P(run(['lean','--print-prefix'],'prefix.txt').strip())
done={'Init':root/'lib/lean/Init.olean','Transfer824':old/'obj/Transfer824.olean'}
files={f.stem:f for f in src.glob('*.lean')}
entries=[]
names=[]
flags=['lean','-t0','-j1','-DwarningAsError=true']
def check(mod):
    if mod in done:return
    f=files[mod]
    data=f.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',data),mod
    inputs=re.findall(r'^import (\w+)$',data,re.M)
    for m in inputs: check(m)
    expected={'Init',*inputs}
    deps=run(['lean','--deps','-R',str(src),str(f)],mod+'.deps.log')
    assert {P(x).resolve() for x in deps.splitlines()}=={done[x].resolve() for x in expected}
    out=obj/(mod+'.olean')
    build=run(flags+['-R',str(src),'-o',str(out),str(f)],mod+'.compiler.log')
    assert not build.strip(),build
    k=run(['leanchecker','-v',mod],mod+'.kernel.log')
    assert k.strip()=='replaying '+mod,k
    done[mod]=out
    stack=[]
    ts=[]
    for line in data.splitlines():
        if line.startswith('namespace '):stack.append(line.split()[1])
        if line.startswith('end '):assert stack.pop()==line.split()[1]
        if line.startswith(('theorem ','lemma ')):ts.append('.'.join(stack+[line.split()[1]]))
    assert not stack and len(ts)>0
    names.extend(ts)
    entries.append(dict(module=mod,source=str(f),bytes=f.stat().st_size,source_sha256=sha(f),
        object=str(out),object_sha256=sha(out),imports={i:sha(done[i]) for i in sorted(expected)},theorems=ts))
    print(mod,len(ts),'checked',flush=True)
entry='ConeTransfer824'
check(entry)
assert set(done)=={'Init','Transfer824',*files}
assert len(set(names))==len(names)
audit=log/'InspectOrdinary.lean'
definitions=['ZF','nat','real','step','tle','code','eval','I','cone','ideal','codedMap',
    'Corollary824','Abacus.computes','UnionCode.Borel','Word.allBasic','Ordinary.assertion',
    'Run.witness','Run.hit','Tree.projection','Rank.ranking']
theorems=['internal_transfer','Abacus.run_iff','Abacus.computes_iff','UnionCode.plain_iff',
    'UnionCode.ranked','Word.every_prefix','Word.only_prefix','Word.basic_exact','Word.allBasic_iff',
    'Ordinary.statement_iff','Approx.project_both','Bad.compile','Run.open_table','Run.same_open',
    'Run.cone_graph','Run.no_hit','Run.diagonal_cone','Run.section_cone','Run.negative_cone','Run.upward_diagonal']
audit.write_text('import '+entry+'\nset_option warningAsError true\nset_option pp.fullNames true\nset_option pp.universes true\n'
    +''.join('#print Brief824.'+n+'\n' for n in definitions)
    +''.join('#check Brief824.'+n+'\n' for n in theorems)
    +''.join('#print axioms '+n+'\n' for n in names))
r=run(flags+[str(audit)],'InspectOrdinary.log')
uses=set()
for name in names:
    m=re.search("^'"+re.escape(name)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",r,re.M)
    assert m,name
    uses.update(x for x in (m.group(1) or '').split(', ') if x)
assert uses<={'propext','Classical.choice.{u}','Quot.sound.{u}'},uses
for e in entries:
    f=P(e['source'])
    assert e['source_sha256']==sha(f)
    assert e['object_sha256']==sha(P(e['object']))
    for dep,digest in e['imports'].items():assert sha(done[dep])==digest
assert run([sys.executable,str(base/'warm.py')],'warm-end.log')==before
assert sha(prev)=='2fc8f9ab3789f7c12255c735c258b7c9c3d8ce0c0d174f0455376ee4eccc22ad'
summary=f"{len(files)} new modules, {len(names)} named theorem axiom checks, {sum(e['bytes'] for e in entries)} new Lean bytes.\nOnly {sorted(uses)}.\nThe whole corollary is open. Neither clause is claimed.\n"
(log/'summary.txt').write_text(summary)
manifest=dict(lean=v,compiler_sha256=sha(P(shutil.which('lean'))),checker_sha256=sha(P(shutil.which('leanchecker'))),
    mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679',entry=entry,flags=flags,LEAN_PATH=env['LEAN_PATH'],
    paper_git_blob='2cc034353cd9a50c6549fd7924becdadce71f143',
    retained_manifest=str(prev),retained_sha256=sha(prev),warm_check_sha256=sha(base/'warm.py'),
    verification_sha256=sha(P(__file__)),modules=entries,
    receipts_sha256={f.name:sha(f) for f in sorted(log.iterdir())},axioms=sorted(uses))
(log/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(summary,sha(log/'manifest.json'))
