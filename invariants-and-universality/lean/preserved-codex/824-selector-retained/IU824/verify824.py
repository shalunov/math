"""Strict independent checks of new modules using the original CohenModel dependency."""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys
P=pathlib.Path
root=P(__file__).resolve().parent
book, user_obj, candidate, output = map(lambda x: P(x).resolve(),sys.argv[1:])
out=output/'obj'
log=output/'receipts'
out.mkdir(parents=True,exist_ok=False)
log.mkdir(parents=True,exist_ok=False)
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def blob(f): return hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\x00'+f.read_bytes()).hexdigest()
lean=book/'lean'
co=lean/'preserved-codex/16410-scoped/CohenModel.lean'
paper=book/'Source/InvariantChoice.tex'
assert blob(co)=='cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9'
assert blob(paper)=='2cc034353cd9a50c6549fd7924becdadce71f143'
assert candidate.name=='Candidate.lean' and candidate.stat().st_size==4773
assert sha(candidate)=='e0a3403299d748c6a8c8ffebe15465c32ae0ec9d9f70c61638e70a7d25b2e9e4'
assert user_obj.name=='CohenModel.olean'
assert sha(user_obj)=='7bb39127c35c27e1e88e726f0aaf27dc8dc189bbcb09de0bbd7d267228ef5016'
assert (lean/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
lock=json.loads((lean/'lake-manifest.json').read_text())
assert next(x['rev'] for x in lock['packages'] if x['name']=='mathlib')=='56a005855ea17e0b0958f73ec801ae140b0a1679'
env=dict(os.environ,LEAN_PATH=str(out)+':'+str(user_obj.parent),LEAN_NUM_THREADS='2')
def run(args,receipt):
 r=subprocess.run(args,text=True,capture_output=True,env=env)
 (log/receipt).write_text('$ '+repr(args)+'\n'+r.stdout+r.stderr+'\nexit '+str(r.returncode)+'\n')
 r.check_returncode()
 return r.stdout
v=run(['lean','--version'],'version.txt')
assert '4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
sysroot=P(run(['lean','--print-prefix'],'sysroot.txt').strip())
init=sysroot/'lib/lean/Init.olean'
newfiles={f.stem:f for f in (root/'src').glob('*.lean')}
newfiles['Candidate']=candidate
names=[]
done={'Init':init,'CohenModel':user_obj}
entries=[dict(module='CohenModel',source_sha256=sha(co),source_git_blob=blob(co),object_sha256=sha(user_obj),kind='pre-existing nominal import, no replay',imports=['Init']),dict(module='Init',object_sha256=sha(init),kind='Lean prelude')]
flags=['lean','-t0','-j1','-DwarningAsError=true']
def check(mod):
 if mod in done: return
 src=newfiles[mod]
 text=src.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',text),mod
 inputs=re.findall(r'^import (\w+)$',text,re.M)
 for m in inputs: check(m)
 expected={'Init',*inputs}
 deps=run(['lean','--deps','-R',str(src.parent),str(src)],mod+'.deps.log')
 assert {P(line).resolve() for line in deps.splitlines()}=={done[t].resolve() for t in expected},deps
 obj=out/(mod+'.olean')
 run(flags+['-R',str(src.parent),'-o',str(obj),str(src)],mod+'.compiler.log')
 assert obj.is_file()
 if mod!='Candidate':
  r=run(['leanchecker','-v',mod],mod+'.kernel.log')
  assert r.strip()=='replaying '+mod,r
 entries.append(dict(module=mod,source_sha256=sha(src),object_sha256=sha(obj),imports={i:sha(done[i]) for i in sorted(expected)},kind='candidate type audit' if mod=='Candidate' else 'new'))
 done[mod]=obj
 stack=[]
 for l in text.splitlines():
  if l.startswith('namespace '): stack.append(l.split()[1])
  if l.startswith('end '): assert stack.pop()==l.split()[1]
  if l.startswith(('theorem ','lemma ')): names.append('.'.join([*stack,l.split()[1]]))
 assert not stack
 print(mod,'checked',flush=True)
check('Transfer824')
assert set(newfiles)==set(done)-{'Init','CohenModel'}
manifest=dict(lean=v.strip(),compiler_sha256=sha(P(shutil.which('lean'))),checker_sha256=sha(P(shutil.which('leanchecker'))),paper_git_blob=blob(paper),mathlib_manifest_sha256=sha(lean/'lake-manifest.json'),modules=entries)
(log/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for e in entries:
 assert sha(done[e['module']])==e['object_sha256']
 if e['module'] in newfiles: assert sha(newfiles[e['module']])==e['source_sha256']
audit=log/'Inspect824.lean'
audit.write_text('import Transfer824\nset_option warningAsError true\nset_option pp.fullNames true\nset_option pp.universes true\n#print Brief824.Corollary824\n#check Brief824.internal_transfer\n#check Brief824.Tree.same_real\n#check Brief824.Inner.tle_iff\n#check Brief824.Inner.eval_iff\n#check Brief824.ZF.read_function\n'+''.join('#print axioms '+n+'\n' for n in names))
r=run(flags+[str(audit)],'Inspect824.log')
for name in names:
 m=re.search("^'"+re.escape(name)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",r,re.M)
 assert m,name
 assert set((m.group(1) or '').split(', '))<={'','propext','Classical.choice.{u}','Quot.sound.{u}'},m.group(0)
summary=f"{len(newfiles)-1} new modules, {len(names)} named theorem axiom checks.\nCandidate is a proposition definition. Whole claim remains open.\n"
(log/'summary.txt').write_text(summary)
print(summary)
