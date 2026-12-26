from pathlib import Path
from collections import Counter
import hashlib,re,csv,subprocess,os
W=Path('/workspace'); F=W/'marker642'; R=F/'receipts'
T=W/'internal642'; C=W/'cm642/release'; H=T/'final/receipts'
def sha(f):
    with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def digest(b):return hashlib.sha256(b).hexdigest()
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
assert os.environ['LEAN_PATH'].split(':')[:3]==[str(F/'obj'),str(T/'final/obj'),str(T/'depobj')]
compiler='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679'
pub='c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32'
hpub='20c85d4946d403a572a096174cfb6f3b859b6839'
orig='ab05863e503c4a058e05dde0ba0342f70e39f464'
assert cmd('git','-C',W/'mathlib','rev-parse','HEAD')==mathlib
assert '4.35.0' in (R/'version.stdout').read_text() and compiler in (R/'version.stdout').read_text()
assert sha(W/'stock/bin/lean')=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
assert sha(W/'stock/bin/leanchecker')=='12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6'
assert blob(T/'source-order.tsv')=='9270c081e2de74ccde3efc75c7830d348cc6d91c'
assert sha(H/'resolved.tsv')=='84ffbab71a5ba82c963e574caf597d4dc1a717d818d6969f238673502f7e6d46'
assert blob(R/'482-source-order.tsv')=='3e04b0c1bfc0c3ae384cde2f6befc5cb1528c271'
assert cmd('git','-C',W/'math','rev-parse','HEAD')==orig
root='invariants-and-universality/lean/'
old_order=W/'math'/root/'verified/post-halfway-ideal-choice-order.tsv'
assert blob(old_order)=='b68fbbae8d608be68103132a7296e381a1f1dc71'
tex=rows(H/'originals.tsv')[0]
(R/'quotient-arity.tex').write_bytes(subprocess.check_output(['git','-C',W/'math','show',tex['revision']+':'+tex['path']]))
assert sha(R/'quotient-arity.tex')==tex['sha256'] and blob(R/'quotient-arity.tex')==tex['blob']=='33520b8b4d0f9249aa374f4815156cf46226d8aa'
(R/'environment.txt').write_text('\n'.join([
  'compiler\t'+compiler,'lean\t'+sha(W/'stock/bin/lean'),'leanchecker\t'+sha(W/'stock/bin/leanchecker'),
  'mathlib\t'+mathlib,
  'shalunov/math\t'+pub+'\t'+root+'preserved-codex/823/source-order.tsv\t'+blob(T/'source-order.tsv')+'\t'+sha(T/'source-order.tsv'),
  'shalunov/math\t'+hpub+'\t'+root+'preserved-codex/482/source-order.tsv\t'+blob(R/'482-source-order.tsv')+'\t'+sha(R/'482-source-order.tsv'),
  'shalunov/math\t'+orig+'\t'+root+'verified/post-halfway-ideal-choice-order.tsv\t'+blob(old_order)+'\t'+sha(old_order),
  'shalunov/math\t'+tex['revision']+'\t'+tex['path']+'\t'+tex['blob']+'\t'+tex['sha256'],
  'prior resolved.tsv\t'+sha(H/'resolved.tsv'),
  'LEAN_NUM_THREADS='+os.environ['LEAN_NUM_THREADS'],'LEAN_PATH='+os.environ['LEAN_PATH']])+'\n')
prev={x['module']:x for x in rows(H/'resolved.tsv')}
new=(R/'order.txt').read_text().splitlines()
assert len(prev)==5819 and len(new)==len(set(new))==27 and not set(prev)&set(new)
assert set(new)==set(x.stem for x in (F/'src').glob('*.lean'))
loaded=[x.split('\t') for x in (R/'resolution.stdout').read_text().splitlines()]
assert len(loaded)==len(dict(loaded)) and set(prev)|set(new)==set(dict(loaded))
public={x['module']:(hpub,x['repository_path'],x['git_blob'],x['sha256_when_recorded']) for x in rows(R/'482-source-order.tsv')}
assert len(public)==274
public.update({x['module']:(pub,x['path'],x['git_blob'],x['source_sha256']) for x in rows(H/'public.tsv')})
assert len(public)==294
prior={x['module'] for x in rows(H/'source.tsv')}|{'IU642TernaryComponents'}
assert len(prior)==6 and not prior&set(public)
project=set(new)|prior|set(public)
resolved={}; result=[]; sources=[]; imports={}; seen=set()
for order,(n,path) in enumerate(loaded,1):
    o=Path(path)
    if n in prev:
        x=prev[n]
        assert o==W/x['object'],(n,o)
        s=W/x['source']; origin=x['provenance']; pin=x['pin']; orig_id=x['position']
    else:
        s=F/'src'/(n+'.lean'); origin='642-final'; pin='local'; orig_id='-'
        assert o==F/'obj'/(n+'.olean')
    ss=sha(s); sb=blob(s); so=sha(o)
    if n in prev:
        assert (ss,sb,so)==(x['source_sha256'],x['source_blob'],x['object_sha256']),n
    else:
        assert ss==(R/(n+'.source.before')).read_text().split()[0]
        assert so==(R/(n+'.object.before')).read_text().split()[0]
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s.read_text())
        assert s.read_bytes().endswith(b'\n')
    if n in project:
        if n in public:
            commit,rpath,pb,ps=public[n]
            assert pb==sb and (not ps or ps==ss),(n,ps,ss)
            member='public/'+n+'.lean'
        elif n in prior:
            commit='retained-642';rpath='-';member=rel(s)
        else:
            commit='final-642';rpath='-';member=rel(s)
        imps=[]
        for line in s.read_text().splitlines():
            if re.match(r'^(?:public |meta )?import ',line):
                imp=line.split('import ',1)[1].split('--')[0].strip()
                for m in imp.split():
                    if m=='all':continue
                    assert m in seen,(n,m)
                    imps.append(m)
        imports[n]=imps
        sources.append([len(sources)+1,n,commit,rpath,member,s.stat().st_size,sb,ss,so,' '.join(imps)])
    resolved[n]=(ss,so)
    seen.add(n)
    result.append([order,n,origin,pin,rel(s),s.stat().st_size,sb,ss,rel(o),o.stat().st_size,so,orig_id])
assert len(sources)==len(project)==327
todo=['IU642Printed']; visited=set()
while todo:
    n=todo.pop()
    if n in visited:continue
    visited.add(n)
    todo.extend(m for m in imports[n] if m in project)
assert visited==project,project-visited
print('Closure',len(loaded),'prior verified by hashes',len(prev),'new',len(new),'reachable project modules',len(visited),flush=True)
write(R/'resolved.tsv','position module provenance pin source bytes source_blob source_sha256 object object_bytes object_sha256 prior_position'.split(),result)
write(R/'source-order.tsv','order module revision repository_path archive_member bytes git_blob source_sha256 object_sha256 direct_imports'.split(),sources)
write(R/'source.tsv','module bytes source_sha256 git_blob object_sha256 direct_imports'.split(),
    [(n,(s:=F/'src'/(n+'.lean')).stat().st_size,resolved[n][0],blob(s),resolved[n][1],' '.join(imports[n])) for n in new])
text=(R/'fresh.stdout').read_text()
axioms=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",text)
names=rows(R/'declarations.tsv')
assert [a for a,b in axioms]==[r['name'] for r in names] and len(axioms)==351
allowed={'Classical.choice','propext','Quot.sound'}
assert 'sorryAx' not in text and 'error:' not in text and 'warning:' not in text
counts=Counter()
for a,b in axioms:
    c=set(re.sub(r'\.\{u\}','',b).split(', ')) if b else set()
    assert c<=allowed,(a,c)
    counts[', '.join(sorted(c)) or 'none']+=1
assert (R/'endpoint.stdout').read_text().endswith("'IU823FO.CM642.printed_CM202_ternary_6_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
(R/'axioms.summary').write_text(f'{len(names)} source declarations\n'+''.join(f'{v}\t{k}\n' for k,v in counts.items()))
print(len(names),counts)
flags='lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'
runs=[]
def run(name,module,stage,command):
    def file(ext):return R/(name+'.'+ext)
    assert file('status').read_text().strip()=='0'
    assert file('stderr').stat().st_size==0
    if stage=='compile':assert not file('stdout').stat().st_size
    if stage=='replay':assert file('stdout').read_text()=='replaying '+module+'\n'
    ss,so=resolved.get(module,('-','-'))
    runs.append([name,stage,module,0,ss,so,sha(file('stdin')) if file('stdin').exists() else '-',sha(file('stdout')),sha(file('stderr')),command])
run('version','-','version','lean --version')
run('preflight','IU642Local','preflight',flags+' --stdin')
for n in new:
    run(n+'.compile',n,'compile',flags+' -o ../obj/'+n+'.olean '+n+'.lean')
    run(n+'.replay',n,'replay','LEAN_NUM_THREADS=1 leanchecker -v '+n)
for n in ['endpoint','resolution','fresh']:run(n,'IU642Printed',n,flags+' --stdin')
write(R/'runs.tsv','basename stage module exit source_sha256 object_sha256 stdin_sha256 stdout_sha256 stderr_sha256 command'.split(),runs)
print('all runs successful',len(runs),'initial and final audit, strict builds and singleton named replays')
for f in ['source.tsv','source-order.tsv','resolved.tsv','runs.tsv','endpoint.stdout','fresh.stdout','IU642Printed.replay.stdout']:
    print(f,sha(R/f))
