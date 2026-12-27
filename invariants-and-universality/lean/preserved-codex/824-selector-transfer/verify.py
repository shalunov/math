"""Strict dependency, source, kernel and metatheory checks for new work alone."""
import hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path as P
assert __debug__
w=P(__file__).resolve().parent
z=w.parent
a=z/'ordinary'
b=P('{original-workspace-root}/scratch/brief')
book=b/'book/invariants-and-universality'
src=w/'src'
out=w/'checked'
obj=out/'obj'
log=out/'receipts'
obj.mkdir(parents=True)
log.mkdir()
env=dict(os.environ,LEAN_PATH=f'{obj}:{a}/final/obj:{a}/check/obj:{z}/clean/obj:{b}/obj',LEAN_NUM_THREADS='1')
sha=lambda f:hashlib.sha256(P(f).read_bytes()).hexdigest()
def run(args,f):
    k=subprocess.run(args,capture_output=True,env=env,text=True)
    (log/f).write_text('LEAN_PATH='+env['LEAN_PATH']+'\n$ '+repr(args)+'\n'+k.stdout+k.stderr+'\nexit '+str(k.returncode)+'\n')
    if k.returncode: print(f,(k.stdout+k.stderr)[-1550:],flush=True)
    k.check_returncode()
    return k.stdout
prior={z/'clean/receipts/manifest.json':'2fc8f9ab3789f7c12255c735c258b7c9c3d8ce0c0d174f0455376ee4eccc22ad',
    a/'check/receipts/manifest.json':'e4aee86cb5c7dedef43ff923faeaa627b3b8c40fe63a284771aa8fd3ecbea4e2',
    a/'final/receipts/manifest.json':'5a4ca5a342777badf07b3ddc3ead4e845e96b2f55ee05f204bc7521bf40fef86'}
for f,d in prior.items():assert sha(f)==d
orig,early,retained=[json.loads(f.read_text()) for f in prior]
warm=run([sys.executable,str(a/'review.py')],'retained-before.log')
lean=run(['lean','--version'],'version.txt').strip()
assert lean==orig['lean']==retained['lean']
root=P(run(['lean','--print-prefix'],'prefix.txt').strip())
for tool,key in [('lean','compiler_sha256'),('leanchecker','checker_sha256')]:
    assert sha(shutil.which(tool))==orig[key]==retained[key]
tex='invariants-and-universality/Source/InvariantChoice.tex'
raw=subprocess.check_output(['git','-C','{original-workspace-root}/math','show',retained['source_commit']+':'+tex])
assert (b/'book'/tex).read_bytes()==raw and sha(b/'book'/tex)==retained['source_sha256']
assert sha(book/'lean/lake-manifest.json')==orig['mathlib_manifest_sha256']
done={'Init':root/'lib/lean/Init.olean','Principal824':a/'final/obj/Principal824.olean'}
old={r['module']:r['object_sha256'] for r in orig['modules']+retained['modules']}
for m,f in done.items():assert sha(f)==old[m]
files={f.stem:f for f in src.glob('*.lean')}
entry='Selector824'
flags=['lean','-t0','-j1','-DwarningAsError=true']
entries=[]
names=[]
def check(m):
    if m in done:return
    assert m not in old
    f=files[m]
    initial=sha(f)
    data=f.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',data),m
    imports=re.findall(r'^import (\w+)$',data,re.M)
    assert len(imports)==1
    check(imports[0])
    expected={'Init',*imports}
    deps=run(['lean','--deps','-R',str(src),str(f)],m+'.deps.log')
    assert {P(x).resolve() for x in deps.splitlines()}=={done[i].resolve() for i in expected}
    o=obj/(m+'.olean')
    assert not run(flags+['-R',str(src),'-o',str(o),str(f)],m+'.compiler.log').strip()
    assert run(['leanchecker','-v',m],m+'.kernel.log').strip()=='replaying '+m
    assert sha(f)==initial
    done[m]=o
    assert data.count('namespace Brief824.Game')==1 and data.strip().endswith('end Brief824.Game')
    th=['Brief824.Game.'+n for n in re.findall(r'^(?:theorem|lemma) (\S+)',data,re.M)]
    assert th
    names.extend(th)
    entries.append(dict(module=m,source=str(f),source_sha256=initial,bytes=f.stat().st_size,
        object=str(o),object_sha256=sha(o),imports={i:sha(done[i]) for i in sorted(expected)},theorems=th))
    print(m,len(th),'checked',flush=True)
check(entry)
assert set(done)=={'Init','Principal824',*files}
assert len(set(names))==len(names)
def audit(label,text):
    f=log/(label+'.lean')
    f.write_text('import '+entry+'\nset_option autoImplicit false\nset_option warningAsError true\nset_option pp.fullNames true\nset_option pp.universes true\n'+text)
    return run(flags+[str(f)],label+'.log')
defs=['ZF','Inner','nat','real','code','eval','I','cone','ideal','tle','codedMap','Corollary824','represented',
    'Word.allBasic','Word.begins','UnionCode.Borel','UnionCode.accepts','Approx.works','Approx.certificate',
    'Tree.projection','Rank.ranking','Indexed.O','Game.turns','Game.owner','Game.hist','Game.slot','Game.follows',
    'Game.words','Game.strategy','Game.key','Game.describes','Game.obeys','Game.wins','Game.chooses','Game.defeat',
    'Game.testCode','Game.counter','Game.rankedSearch','Game.loss','Game.validOn','Game.determined']
heads=['internal_transfer','ideal_transfer','ordinary_principal','Game.as_real','Game.as_strategy','Game.ordinary_play',
    'Game.fixed_strategy','Game.determined_up','Game.failure_code','Game.failure_exact','Game.selector_transfer','Game.coded_selector_transfer']
audit('Types', ''.join('#print Brief824.'+n+'\n' for n in defs)+''.join('#check Brief824.'+n+'\n' for n in heads))
r=audit('Axioms',''.join('#print axioms '+n+'\n' for n in names))
uses=set()
for n in names:
    match=re.search("^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",r,re.M)
    assert match,n
    uses.update(x for x in (match.group(1) or '').split(', ') if x)
assert uses<={'propext','Classical.choice.{u}','Quot.sound.{u}'},uses
for e in entries:
    assert sha(e['source'])==e['source_sha256'] and sha(e['object'])==e['object_sha256']
    for k,v in e['imports'].items(): assert sha(done[k])==v
assert run([sys.executable,str(a/'review.py')],'retained-after.log')==warm
for f,d in prior.items():assert sha(f)==d
summary=f"{len(entries)} new modules. {len(names)} named theorem audits. {sum(e['bytes'] for e in entries)} bytes of new Lean source. Standard axioms {sorted(uses)}.\nCounterplay and coded selector transfer only. Neither clause of the corollary has been proved.\n"
(log/'summary.txt').write_text(summary)
manifest={k:retained[k] for k in ['lean','compiler_sha256','checker_sha256','mathlib','source_commit','paper_git_blob','source_bytes','source_sha256','cohen_commit','cohen_blob','cohen_source_sha256']}
manifest.update(entry=entry,endpoint='Brief824.Game.coded_selector_transfer',flags=flags,LEAN_PATH=env['LEAN_PATH'],
    mathlib_manifest_sha256=orig['mathlib_manifest_sha256'],prior_manifests={str(f):d for f,d in prior.items()},
    modules=entries,axioms=sorted(uses),verification_sha256=sha(P(__file__)),review_sha256=sha(a/'review.py'),
    receipts_sha256={f.name:sha(f) for f in sorted(log.iterdir())})
(log/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(summary,sha(log/'manifest.json'))
