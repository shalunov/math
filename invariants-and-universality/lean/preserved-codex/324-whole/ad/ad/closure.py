"""Build and verify the actual transitive environment in import order, in the owner workspace."""
from pathlib import Path
import csv,hashlib,os,re,collections
root=Path(__file__).resolve().parent.parent
os.chdir(root)
base=Path('ad')
rec=base/'receipt'
def sha(p):
    with p.open('rb') as f:
        h=hashlib.sha256()
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
        return h.hexdigest()
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def rows(p):
    with open(p) as f:return list(csv.DictReader(f,delimiter='\t'))
inputs={r['module']:r for r in rows(rec/'inputs.tsv')}
prior={r['module']:r for r in rows('bridge/receipt/closure.tsv')}
for r in rows(rec/'upstream/index.tsv'):
    p=rec/'upstream'/r['file']
    assert blob(p)==r['git_blob'],p
def source(p):
    s=p.as_posix()
    if '.lake/build/lib/lean/' in s:
        return 'mathlib-or-package',Path(s.replace('.lake/build/lib/lean/','')).with_suffix('.lean')
    if s.startswith('ad/build/'):
        if p.stem in inputs:return 'public',base/'imports'/p.with_suffix('.lean').name
        return 'new',base/'src'/p.with_suffix('.lean').name
    if s.startswith('build/'):return 'retained',Path('src',s[6:]).with_suffix('.lean')
    return 'lean',Path(s.replace('/lib/lean/','/src/lean/').replace('/src/lean/Lake/','/src/lean/lake/Lake/')).with_suffix('.lean')
counts=collections.Counter()
seen=set()
stockmatch=0
auditcount=0
public_hash={u:h for status,u,h in (l.split() for l in (rec/'deps.log').read_text().splitlines()) if status in ('built','existing')}
assert len(public_hash)==len(inputs)
env=(rec/'environment.tsv').read_text().splitlines()
with (rec/'closure.tsv').open('w') as out,(rec/'project.tsv').open('w') as pr:
    wr=csv.writer(out,delimiter='\t',lineterminator='\n')
    pw=csv.writer(pr,delimiter='\t',lineterminator='\n')
    wr.writerow(['order','module','origin','source','source_sha256','olean','olean_sha256','olean_private_sha256','olean_server_sha256','ir_sha256','git_blob'])
    pw.writerow(['order','module','origin','archive_path','sha256','olean_sha256','git_blob','imports','public_path'])
    for idx,line in enumerate(env,1):
        m,full=line.split('\t')
        assert m not in seen
        seen.add(m)
        p=Path(full).relative_to(root)
        status,src=source(p)
        sh,oh=sha(src),sha(p)
        counts[status]+=1
        if m in prior and status in ('lean','mathlib-or-package','retained'):
            assert sh==prior[m]['source_sha256'] and oh==prior[m]['olean_sha256'],m
            stockmatch+=1
        git=''
        if status in ('public','retained','new'):
            git=blob(src)
            if m in inputs:
                assert git==inputs[m]['git_blob'] and sh==inputs[m]['sha256'] and oh==public_hash[m],m
                imports=inputs[m]['imports']
            else:
                assert status=='new' and m.startswith('IU324')
                imports=','.join(re.findall(r'^import (\S+)',src.read_text(),re.M))
                for role in ['strict','kernel','axioms']:
                    log=(rec/(m+'-'+role+'.log')).read_text()
                    assert sh in log and oh in log and role+' exit 0' in log and 'error:' not in log and 'sorryAx' not in log,m
                    if role=='kernel':assert 'replaying '+m in log
                    if role=='strict':assert '--trust=0' in log and '-DwarningAsError=true' in log
                    if role=='axioms':
                        audit=src.with_name(m+'Audit.lean')
                        assert sha(audit) in log,m
                        count=log.count('depends on axioms:')+log.count('does not depend on any axioms')
                        assert count==audit.read_text().count('#print axioms')==len(re.findall(r'^theorem ',src.read_text(),re.M)),m
                        auditcount+=count
                        for ax in re.findall(r'depends on axioms: \[([^]]+)\]',log,re.S):
                            assert set(s.strip() for s in ax.split(','))<={'propext','Classical.choice','Quot.sound'},m
            assert all(i in seen for i in imports.split(',') if i in inputs or i.startswith('IU324')),m
            pw.writerow([idx,m,status,src.as_posix(),sh,oh,git,imports,inputs.get(m,{}).get('path','')])
        aux=[p.with_suffix(s) for s in ('.olean.private','.olean.server','.ir')]
        wr.writerow([idx,m,status,src,sh,p,oh,*(sha(q) if q.exists() else '' for q in aux),git])
assert set(inputs)<=seen and counts['public']==206 and counts['retained']==1 and counts['new']==17
assert 'print exit 0' in (rec/'printed.log').read_text() and 'env exit 0' in (rec/'env.log').read_text()
assert blob(Path('receipt/Canonical-Equivalences.tex'))=='1d028a0c2a0ed9245c28009f3adf898ee71ba9a0'
assert sha(Path('mathlib/lake-manifest.json'))=='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
print('Exact loaded closure',len(env),dict(counts))
print('Unchanged stock and retained objects compared against earlier receipt',stockmatch)
print('New declarations, separately audited with standard axioms only',auditcount)
print('Upstream Git blobs, SHA-256, import order, strict, kernel and axiom receipts verified')
print('closure.tsv',sha(rec/'closure.tsv'))
print('project.tsv',sha(rec/'project.tsv'))
