from pathlib import Path
from collections import Counter
import hashlib,re,csv,subprocess,os
W=Path('/workspace')
T=W/'internal642'; F=T/'final'; R=F/'receipts'; C=W/'cm642/release'
def sha(f):
    with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def blob(f):
    b=f.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def rows(f):
    with f.open() as stream:return list(csv.DictReader(stream,delimiter='\t'))
def write(f,fields,content):
    with f.open('w') as s:
        print(*fields,sep='\t',file=s)
        for line in content: print(*line,sep='\t',file=s)
def cmd(*a):return subprocess.check_output(a,text=True).strip()
def rel(f):return str(f.relative_to(W))
assert os.environ['LEAN_NUM_THREADS']=='1'
assert os.environ['LEAN_PATH'].split(':')[0:2]==[str(F/'obj'),str(T/'depobj')]
compiler='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679'
pub='c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32'
assert cmd('git','-C',W/'mathlib','rev-parse','HEAD')==mathlib
assert '4.35.0' in (R/'version.stdout').read_text() and compiler in (R/'version.stdout').read_text()
assert sha(W/'stock/bin/lean')=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
assert sha(W/'stock/bin/leanchecker')=='12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6'
assert blob(T/'source-order.tsv')=='9270c081e2de74ccde3efc75c7830d348cc6d91c'
pins=rows(C/'receipts/book-and-donors.tsv')
assert cmd('git','-C',W/'math','rev-parse',pins[0]['revision']+':'+pins[0]['path'])==pins[0]['blob']=='33520b8b4d0f9249aa374f4815156cf46226d8aa'
assert sha(C/'receipts/inputs.tsv')=='89d3f42ec11d8df1fbba50beec360497f4b07bd26266a5b618ca649d193ea6ae'
assert sha(C/'receipts/project.after.tsv')=='d6c857f3945de03b19e65d35fd6d8208b8860834cc2f9ed8117a1440e895038e'
(R/'environment.txt').write_text('\n'.join([
  'compiler\t'+compiler,'lean\t'+sha(W/'stock/bin/lean'),'leanchecker\t'+sha(W/'stock/bin/leanchecker'),
  'mathlib\t'+mathlib,'shalunov/math\t'+pub+'\tinvariants-and-universality/lean/preserved-codex/823/source-order.tsv\t'+blob(T/'source-order.tsv')+'\t'+sha(T/'source-order.tsv'),
  'prior inputs.tsv\t'+sha(C/'receipts/inputs.tsv'),'prior project.after.tsv\t'+sha(C/'receipts/project.after.tsv'),
  'LEAN_NUM_THREADS='+os.environ['LEAN_NUM_THREADS'],'LEAN_PATH='+os.environ['LEAN_PATH']])+'\n')
prev={x['module']:x for x in rows(C/'receipts/inputs.tsv')}
deps={x['module']:x for x in rows(T/'source-order.tsv')[:20]}
src=['IU642Internal','IU642Absoluteness','IU642Transport','IU642Restriction','IU642Local']
donor='IU642TernaryComponents'
assert len(prev)==5070 and len(deps)==20
loaded=[x.split('\t') for x in (R/'resolution.stdout').read_text().splitlines()]
assert len(loaded)==len(dict(loaded)) and set(prev)|set(deps)|set(src)|{donor} <= set(dict(loaded))
resolved={}; result=[]; pcount=Counter()
for order,(n,path) in enumerate(loaded,1):
    o=Path(path); orig='-'
    if n in prev:
        x=prev[n]
        assert o==W/x['object'],(n,o)
        s=W/x['source']; origin=x['provenance']; pin=x['source_pin_or_origin']; orig=x['order']
    elif n in deps:
        s=T/'deps'/(n+'.lean'); origin='public-823-input'; pin=pub
        assert o==T/'depobj'/(n+'.olean')
    elif n in src:
        s=F/'src'/(n+'.lean'); origin='new-642'; pin='local'
        assert o==F/'obj'/(n+'.olean')
    elif n==donor:
        s=C/'src'/(n+'.lean'); origin='checked-642-input'; pin='local'
        assert o==C/'obj'/(n+'.olean')
    else:
        assert n.split('.')[0] in ('Lean','Std'),n
        s=W/'stock/src/lean'/(n.replace('.','/')+'.lean'); origin='stock'; pin=compiler
        assert o==W/'stock/lib/lean'/(n.replace('.','/')+'.olean')
    ss=sha(s); sb=blob(s); so=sha(o)
    if n in prev:
        assert (ss,sb,so)==(x['source_sha256'],x['source_blob'],x['object_sha256']),n
    if n in deps:
        assert (ss,sb)==(deps[n]['source_sha256'],deps[n]['git_blob']),n
    if n==donor:
        assert ss=='9c85d0f9d2549afecbf652b24386400fa489d0c5f7e78785a03a14809b99ccd9'
        assert so=='1e4ce21b4aec0daa47e2004c9d788c06357d23958a84a4e2e6fd09f8fb804e0a'
    if n in src:
        assert ss==(R/(n+'.source.before')).read_text().split()[0]
        assert so==(R/(n+'.object.before')).read_text().split()[0]
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s.read_text())
        assert s.read_bytes().endswith(b'\n')
    pcount[origin]+=1
    resolved[n]=(ss,so)
    result.append([order,n,origin,pin,rel(s),s.stat().st_size,sb,ss,rel(o),o.stat().st_size,so,orig])
write(R/'resolved.tsv','position module provenance pin source bytes source_blob source_sha256 object object_bytes object_sha256 prior_id'.split(),result)
write(R/'source.tsv','module bytes source_sha256 git_blob object_sha256 direct_imports'.split(),
    [(n,(s:=F/'src'/(n+'.lean')).stat().st_size,resolved[n][0],blob(s),resolved[n][1],' '.join(re.findall('^import (.+)',s.read_text(),re.M))) for n in src])
write(R/'public.tsv','module revision path git_blob source_sha256 object_sha256'.split(),
    [(n,pub,d['path'],d['git_blob'],*resolved[n]) for n,d in deps.items()])
(R/'originals.tsv').write_text((C/'receipts/book-and-donors.tsv').read_text())
after=''.join(n+'\t'+'\t'.join(resolved[n])+'\n' for n,_,_ in (l.split('\t') for l in (C/'receipts/project.after.tsv').read_text().splitlines()))
assert after==(C/'receipts/project.after.tsv').read_text()
(R/'project.after.tsv').write_text(after)
print('resolution',len(loaded),pcount,flush=True)
for p in [R/'four',R]:
    text=(p/'fresh.stdout').read_text()
    axioms=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",text)
    names=rows(p/'declarations.tsv')
    assert [a for a,b in axioms]==[r['name'] for r in names]
    allowed={'Classical.choice','propext','Quot.sound'}
    assert 'sorryAx' not in text
    counts=Counter()
    for a,b in axioms:
        c=set(re.sub(r'\.\{u\}','',b).split(', ')) if b else set()
        assert c<=allowed,(a,c)
        counts[', '.join(sorted(c)) or 'none']+=1
    (p/'axioms.summary').write_text(f'{len(names)} source declarations\n'+''.join(f'{v}\t{k}\n' for k,v in counts.items()))
    print(p.name,len(names),counts)
flags='lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'
runs=[]
def run(p,name,module,stage,command):
    def file(ext):return p/(name+'.'+ext)
    assert file('status').read_text().strip()=='0'
    assert file('stderr').stat().st_size==0
    if stage=='replay':assert file('stdout').read_text()=='replaying '+module+'\n'
    if stage=='compile' and module in src:assert file('stdout').stat().st_size==0
    sh,oh=resolved.get(module,('-','-'))
    if stage in ['fresh','resolution']:
        group=src if p==R else src[:-1]
        sh=hashlib.sha256(''.join(n+'\t'+resolved[n][0]+'\n' for n in group).encode()).hexdigest()
        oh=hashlib.sha256(''.join(n+'\t'+resolved[n][1]+'\n' for n in group).encode()).hexdigest()
    runs.append([rel(p),stage,module,0,sh,oh,sha(file('stdin')) if file('stdin').exists() else '-',sha(file('stdout')),sha(file('stderr')),command])
for n in deps:
    run(T/'log',n+'.compile',n,'compile',flags+' -o ../depobj/'+n+'.olean '+n+'.lean')
run(T/'log','joint','preflight','joint',flags+' --stdin')
for n in src:
    run(R,n+'.compile',n,'compile',flags+' -o ../obj/'+n+'.olean '+n+'.lean')
    run(R,n+'.replay',n,'replay','leanchecker -v '+n)
for p in [R/'four',R]:
    for n in ['resolution','fresh']:run(p,n,'all-new' if p==R else 'first-four',n,flags+' --stdin')
run(R,'version','stock','version','lean --version')
write(R/'runs.tsv','dir stage module exit source_sha256 object_sha256 stdin_sha256 stdout_sha256 stderr_sha256 command'.split(),runs)
print('success',len(runs),'runs including original public prerequisite builds, preflight, isolated new checks and version')

