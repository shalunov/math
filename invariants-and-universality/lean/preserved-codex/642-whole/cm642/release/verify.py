from pathlib import Path
import sys, os, re, subprocess, csv, shlex, hashlib, json
W=Path('/workspace')
here=Path.cwd()
out=here.parent/'receipts'
module='IU642TernaryComponents'
src=Path(module+'.lean')
obj=Path('../obj')/(module+'.olean')
def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def gitblob(path):
    b=path.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
deps=W/'assembly482/receipts/resolved.tsv'
old={r['module']:r for r in csv.DictReader(deps.open(),delimiter='\t')}
def ident():
    return ''.join(f'{n}\t{sha(W/old[n]["source"])}\t{sha(W/old[n]["object"])}\n' for n in old if old[n]['provenance'] not in ['stock','mathlib','aesop','batteries','Qq','importGraph','proofwidgets','LeanSearchClient','plausible'])
flags=['--trust=0','-j1','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
log=out/'runs.tsv'
log.write_text('stage\tmodule\texit\tsource_sha256\tobject_sha256\tstdin_sha256\tstdout_sha256\tstderr_sha256\tcommand\n')
def run(action,cmd,stdin=None):
    f=out/(action+'.stdout')
    g=out/(action+'.stderr')
    u=out/(action+'.stdin')
    if stdin!=None:u.write_text(stdin)
    with f.open('wb') as fo, g.open('wb') as fe:
        res=subprocess.run(cmd,input=(None if stdin==None else stdin.encode()),stdout=fo,stderr=fe)
    rc=res.returncode
    (out/(action+'.status')).write_text(str(rc)+'\n')
    show=shlex.join(cmd)+(' < '+str(u.relative_to(here.parent)) if stdin!=None else '')+' > receipts/'+f.name+' 2> receipts/'+g.name
    show='cd src && '+show.replace('receipts/', '../receipts/')
    with log.open('a') as outlog:outlog.write('\t'.join([action,module,str(rc),sha(src),sha(obj) if obj.is_file() and action not in ['version'] else '-',sha(u) if stdin!=None else '-',sha(f),sha(g),show])+'\n')
    print(action,rc,sha(src),flush=True)
    if rc!=0:
        print(f.read_text()[:1250],g.read_text()[:300])
        sys.exit(rc)
    return f.read_text()
s=src.read_text()
assert s.endswith('\n') and not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
s0=sha(src)
(out/'source.tsv').write_text('module\tbytes\tsha256\tblob\timports\n'+module+'\t'+str(src.stat().st_size)+'\t'+s0+'\t'+gitblob(src)+'\t'+' '.join(re.findall(r'^import (.+)',s,re.M))+'\n')
(out/'project.before.tsv').write_text(ident())
pins='lean\t'+sha(W/'stock/bin/lean')+'\nleanchecker\t'+sha(W/'stock/bin/leanchecker')+'\nmathlib\t'+subprocess.check_output(['git','-C',str(W/'mathlib'),'rev-parse','HEAD'],text=True)+'assembly482/receipts/resolved.tsv\t'+sha(deps)+'\n'+'LEAN_NUM_THREADS='+os.environ['LEAN_NUM_THREADS']+'\nLEAN_PATH='+os.environ['LEAN_PATH']+'\n'
(out/'environment.txt').write_text(pins)
v=run('version',['lean','--version'])
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v and '56a005855ea17e0b0958f73ec801ae140b0a1679' in pins
run('compile',['lean',*flags,'-o',str(obj),str(src)])
assert not (out/'compile.stdout').stat().st_size and not (out/'compile.stderr').stat().st_size
o0=sha(obj)
r=run('replay',['leanchecker','-v',module])
assert r.strip()=='replaying '+module
ns='InvariantsUniversality.Chapter6.CM202'
child=''
names=[]
for line in s.splitlines():
    if line.startswith('namespace '):
        x=line.split()[1]
        child='' if x==ns else x+'.'
    if line in ['end LiftGame','end Test']:child=''
    m=re.match(r'^(theorem|def|abbrev|structure) ([^ (:{]+)',line)
    if m:names.append(ns+'.'+child+m.group(2))
assert len(set(names))==len(names)
(out/'declarations.txt').write_text('\n'.join(names)+'\n')
header='import '+module+'\n\n'
targets='Blocks Marker LiftGame.Determined LiftGame.winsI LiftGame.winsII Test.table Test.descent Test.Good Frequencies Shows valid color selected output proportions'.split()
t=run('telescope',['lean',*flags,'--stdin'],header+'set_option pp.universes true\n'+'\n'.join('#check '+n for n in names)+'\n'+'\n'.join('#print '+ns+'.'+n for n in targets)+'\n')
a=run('axioms',['lean',*flags,'--stdin'],header+'\n'.join('#print axioms '+n for n in names)+'\n')
only=set()
for n in names:
    assert "'"+n+"' " in a, n
for axs in re.findall(r'depends on axioms: \[([^\]]*)\]',a):only.update(x.strip() for x in axs.split(','))
assert only<=set(['propext','Quot.sound','Classical.choice']) and len(only)>0 and 'sorryAx' not in a
(out/'axioms.summary').write_text(str(len(names))+' source declarations\n'+', '.join(sorted(only))+'\n')
namespaths=run('resolution',['lean',*flags,'--stdin'],header+'''open Lean in
run_cmd do
  for n in (← getEnv).allImportedModuleNames do
    let file ← Lean.findOLean n
    IO.println s!"{n}\\t{file}"
''')
resolved=[]
for line in namespaths.splitlines():
    n,fp=line.split('\t')
    current=Path(fp).resolve()
    if n==module:
        assert current==obj.resolve()
        continue
    r=old[n]
    assert current==(W/r['object']).resolve(),(n,fp,r['object'])
    assert sha(current)==r['object_sha256'],n
    resolved.append(r)
with (out/'inputs.tsv').open('w') as stream:
    writer=csv.DictWriter(stream,fieldnames=list(resolved[0]),delimiter='\t',lineterminator='\n')
    writer.writeheader()
    writer.writerows(resolved)
post=ident()
(out/'project.after.tsv').write_text(post)
assert post==(out/'project.before.tsv').read_text()
for line in post.splitlines():
    n,hs,ho=line.split('\t')
    assert hs==old[n]['source_sha256'] and ho==old[n]['object_sha256'],n
assert s0==sha(src) and o0==sha(obj)
assert len(resolved)==len(old)==len({r['module'] for r in resolved})
print('OK',len(names),sorted(only),len(resolved),s0,o0)

