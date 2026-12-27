"""Validate the union of the provider release and this delta without compiling providers."""
from pathlib import Path
import csv, hashlib, os, re, sys
base=Path(os.environ['BASE'])
rows=list(csv.DictReader(Path('complete-closure.tsv').read_text().splitlines(), delimiter='\t'))
old=list(csv.DictReader((base/'complete-closure.tsv').read_text().splitlines(), delimiter='\t'))
assert rows[:113] == old and len(old)==113
new=Path('modules').read_text().splitlines()
order=Path('order').read_text().splitlines()
assert [r['module'] for r in rows]==order==[r['module'] for r in old]+new
assert len(order)==len(set(order))==130 and len(new)==17
assert set(Path('src').glob('*.lean'))=={Path(r['local']) for r in rows[113:]}
names=set(order)
seen=set()
stock=set()
edges=['module\tline\timport_statement\towner']
roots=[]
for row in rows:
    m=row['module']
    f=(Path('.') if m in new else base)/row['local']
    b=f.read_bytes()
    assert row['sha256']==hashlib.sha256(b).hexdigest() and row['bytes']==str(len(b)),f
    assert row['git_blob']==hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest(),f
    ns=[]
    for i,line in enumerate(b.decode().splitlines(),1):
        if m in new:
            if line.startswith('namespace '): ns.append(line.split()[1])
            if line.startswith('end '): assert ns.pop()==line.split()[1]
            if line.startswith('theorem '): roots.append('.'.join(ns+[line.split()[1]]))
        a=re.match(r'^(?:(?:public|private|protected|meta|all) )*import (?:(?:public|private|protected|meta|all) )*(\S+)',line)
        if not a:continue
        dep=a.group(1)
        if dep in names:
            assert dep in seen,(m,dep)
            kind='delta' if dep in new else 'base'
        else:
            assert dep.split('.')[0] in ['Lean','Std','Mathlib','Qq','Batteries','Aesop'],(m,dep)
            stock.add(dep)
            kind='stock'
        edges.append(f'{m}\t{i}\t{line}\t{kind}')
    assert not ns
    seen.add(m)
assert roots==re.findall(r'^#print axioms (.*)$',Path('Audit.lean').read_text(),re.M)
assert len(roots)==len(set(roots))==86
expected={'all-imports.tsv':'\n'.join(edges)+'\n','all-stock-roots':'\n'.join(sorted(stock))+'\n'}
for f,txt in expected.items():
    if sys.argv[1:]==['--record']: Path(f).write_text(txt)
    else: assert Path(f).read_text()==txt,f
print('PASS',len(rows),'modules in build order,',len(edges)-1,'import lines,',len(stock),'stock roots')
print('PASS SHA-256, Git blob identity and size of every source')
print('PASS 113 source records from the internal-tables provider manifest')
print('PASS new sources',len(new),'modules,',sum(int(r['bytes']) for r in rows[113:]),'bytes,',len(roots),'named theorems')
if 'VERIFIED_PROVIDERS' in os.environ:
    dirs=[Path(x) for x in os.environ['VERIFIED_PROVIDERS'].split(':')]
    for m in order:
        obj=Path(m.replace('.','/')+'.olean')
        assert sum((d/obj).exists() for d in dirs)==int(m not in new),m
    print('PASS unique provider objects and no delta objects on provider paths')
