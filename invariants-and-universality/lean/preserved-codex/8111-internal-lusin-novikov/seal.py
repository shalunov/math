from pathlib import Path as P
import csv,hashlib,sys,zipfile,re,os
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def table(p):
    return list(csv.DictReader(P(p).open(), delimiter='\t'))
def tsv(p,rows):
    with P(p).open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
def raw(p):return P(p).read_bytes()
dc='b6ad93fdafb2e986dd14702ca9a185824e12d44b1a6a02fa81bb439e251556f4'
pub='4a3920449e2f988044fcf66924b2bfef306c85f7'
assert sha(raw('inputs/frozen-source-order.tsv'))=='b84105f7c5eb6fe0b81f63526839e3abc39fb83347a3d5bdb744ce9d64e01a15'
assert raw('inputs/before.log')==raw('inputs/after.log') and dc in P('inputs/after.log').read_text()
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
rows=table('inputs/frozen-source-order.tsv')
assert len(rows)==102
locked=set()
for row in rows:
    m=row['module']
    dcmod=row['origin']=='new'
    if dcmod:row['origin']='V0-SHA256-'+dc
    else:assert row['origin']==pub
    base=P('../dc') if dcmod else P('..')
    src=raw(base/'src'/(m+'.lean'))
    assert sha(src)==row['source_sha256'] and blob(src)==row['git_blob']
    assert sha(raw(base/'build'/(m+'.olean')))==row['olean_sha256']
    assert ','.join(re.findall(r'^import (\w+)',src.decode(),re.M))==row['imports']
    locked.add(m)
order=P('order.txt').read_text().split()
receipts=table('receipts.tsv')
assert order==[r['module'] for r in receipts]
assert len(order)==10 and set(order)=={p.stem for p in P('src').glob('*.lean')}=={p.stem for p in P('build').glob('*.olean')}
assert len(locked)==102 and not locked.intersection(order)
for result in receipts:
    m=result['module']
    f='src/'+m+'.lean'
    s=raw(f)
    b=raw('build/'+m+'.olean')
    r=raw('logs/'+m+'.log')
    k=raw('logs/'+m+'.kernel.log')
    assert not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b',s)
    assert not re.search(rb'error:|warning:|sorryAx',r)
    assert result['strict_rc']==result['kernel_rc']=='0'
    assert sha(r)==result['strict_log_sha256'] and sha(k)==result['kernel_log_sha256']
    assert k.strip()==('replaying '+m).encode()
    assert sha(s)==result['source_sha256'] and sha(b)==result['olean_sha256'] and str(len(b))==result['olean_bytes']
    assert not r or m=='LN8111Audit'
    rows.append(dict(result,origin='LN',path=f,git_blob=blob(s),imports=','.join(re.findall(r'^import (\w+)',s.decode(),re.M))))
deps={}
for row in rows:
    m=row['module']
    im=set(row['imports'].split(','))-{'','Lean','Init'}
    assert im<=set(deps),m
    deps[m]=im.union(*(deps[k] for k in im))
assert deps['LN8111Audit']|{'LN8111Audit'}==set(deps)
print('Combined closure from audit including itself:',len(deps))
print('Production closure including itself:',len(deps['LN8111Witnesses'])+1)
print('Public and V0 modules via production:',sum(row['origin']==pub and row['module'] in deps['LN8111Witnesses'] for row in rows),sum(row['origin'].startswith('V0-') and row['module'] in deps['LN8111Witnesses'] for row in rows))
tsv('source-order.tsv',rows)
decl={r['declaration']:r for r in table('declarations.tsv')}
audit=[]
for line in P('logs/LN8111Audit.log').read_text().splitlines():
    match=re.fullmatch(r"'(IU8111DC\.LN\.[^']+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)",line)
    if not match:continue
    name=match[1]
    axioms=match[2] or ''
    assert set(axioms.split(', '))<={'','propext','Classical.choice','Quot.sound'}
    audit.append(dict(decl.pop(name),transitive_axioms=axioms))
assert len(audit)==77 and not decl
tsv('axioms.tsv',audit)
print('Audited names',len(audit),'theorems',sum(a['kind']=='theorem' for a in audit))
if '--seal' not in sys.argv:sys.exit(0)
files=['README.md','order.txt','receipts.tsv','source-order.tsv','declarations.tsv','axioms.tsv','validation.log','verify_inputs.py','validate.py','check','verify','prepare_audit.py','seal.py']
for folder in ['inputs','src','logs','build']:
    files += [str(p) for p in P(folder).iterdir() if p.is_file()]
data={f:raw(f) for f in sorted(files)}
data['SHA256SUMS']=''.join(sha(v)+'  '+k+'\n' for k,v in data.items()).encode()
dest=P('IU-8.11.1-DC-internal-Lusin-Novikov-b6ad93fd.zip')
with zipfile.ZipFile(dest,'x') as z:
    for name,b in sorted(data.items()):
        info=zipfile.ZipInfo(name)
        info.external_attr=(0o100755 if name in ['check','verify'] else 0o100644)<<16
        z.writestr(info,b,zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None and z.namelist()==sorted(data)
    assert all(z.read(k)==b for k,b in data.items())
    for line in z.read('SHA256SUMS').decode().splitlines():
        h,k=line.split('  ',1)
        assert sha(z.read(k))==h
print(dest.resolve(),dest.stat().st_size,sha(raw(dest)),len(data))
