from pathlib import Path
import json,os,re,subprocess,shlex,hashlib,datetime
order=Path('waveOrder.txt').read_text().splitlines()
assert len(set(order))==len(order)==len(list(Path('wave').glob('*.lean')))
assert order[-1]=='IU846Whole'
flags=['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
decl=[]
for m in order:
 s=Path('wave',m+'.lean').read_text()
 ns,=re.findall(r'^namespace ([\w.]+)',s,re.M)
 assert not re.search(r'\b(sorry|admit|unsafe|native_decide|axiom|set_option)\b',s)
 for k,d in re.findall(r"^(theorem|def|structure) ([\w.']+)",s,re.M):decl.append([m,k,ns+'.'+d])
 txt=Path('waveLogs',m+'.kernel').read_text()
 assert 'replaying '+m+'\n' in txt and 'exit 0' in txt and sha('waveOut/'+m+'.olean') in txt
 t=Path('waveLogs',m+'.strict').read_text()
 assert 'exit 0' in t and sha('waveOut/'+m+'.olean') in t and sha('wave/'+m+'.lean') in t
 assert shlex.join(flags) in t and 'warning:' not in t and 'error:' not in t
assert len(set(d for m,k,d in decl))==len(decl)
print('modules',len(order),'theorems',sum(k=='theorem' for m,k,d in decl),'explicit declarations',len(decl),flush=True)
a=Path('waveAudit')
a.mkdir(exist_ok=True)
a.joinpath('Declarations.json').write_text(json.dumps(decl,ensure_ascii=False,indent=2)+'\n')
for name,cmd in [('Types',lambda k,d:('#check ' if k=='theorem' else '#print ')+d),('Axioms',lambda k,d:'#print axioms '+d)]:
 a.joinpath(name+'.lean').write_text('import IU846Whole\n\n'+''.join(cmd(k,d)+'\n' for _,k,d in decl))
os.environ['LEAN_PATH']=str(Path('waveOut').resolve())+':'+os.environ['LEAN_PATH']
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
for n in ['Toolchain','Types','Axioms']:
 p=str(a/(n+'.lean'))
 args=['lean','--version'] if n=='Toolchain' else ['lean',*flags,'-R','waveAudit',p]
 inputs=['waveOrder.txt','wave_check.py','wave_audit.py','waveAudit/Declarations.json'] if n=='Toolchain' else [p,'waveOut/IU846Whole.olean']
 log=Path('waveLogs',n+'.log')
 if not log.exists():
  with log.open('x') as f:
   print(now(),shlex.join(args),file=f)
   for x in inputs:print(sha(x),x,file=f)
   f.flush()
   r=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT)
   print(now(),'exit',r.returncode,file=f)
 t=log.read_text()
 assert 'exit 0' in t and all(sha(x) in t for x in inputs),str(log)
 print('checked',n,flush=True)
t=Path('waveLogs/Axioms.log').read_text()
for m,k,d in decl:assert "'"+d+"'" in t,d
for axioms in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',t):
 assert set(x.strip() for x in axioms.split(',')) <= {'propext','Classical.choice','Quot.sound'},axioms
assert not re.search(r'sorryAx|error:|warning:',t)
print('axiom audit complete',flush=True)
