"""Read and validate the full import order, including public meta imports."""
from pathlib import Path
import csv, hashlib, re, sys
rows=list(csv.DictReader(Path('complete-closure.tsv').read_text().splitlines(), delimiter='\t'))
prior=['prior/prior/providers','prior/prior/modules','prior/wadge-order','prior/modules','complete-modules']
assert [r['module'] for r in rows]==sum((Path(n).read_text().splitlines() for n in prior),[])
assert len(set(r['module'] for r in rows))==len(rows)==113
names={r['module'] for r in rows}
mods=set()
stock=set()
edges=['module\tline\timport_statement\towner']
for row in rows:
    m=row['module']
    f=Path(row['local'])
    b=f.read_bytes()
    assert row['sha256']==hashlib.sha256(b).hexdigest() and row['bytes']==str(len(b)),f
    assert row['git_blob']==hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest(),f
    for i,line in enumerate(b.decode().splitlines(),1):
        a=re.match(r'^(?:(?:public|private|protected|meta|all) )*import (?:(?:public|private|protected|meta|all) )*(\S+)',line)
        if not a:continue
        dep=a.group(1)
        if dep in names:
            assert dep in mods,(m,dep)
            kind='included'
        else:
            assert dep.split('.')[0] in ['Lean','Std','Mathlib','Qq','Batteries','Aesop'],(m,dep)
            stock.add(dep)
            kind='stock'
        edges.append(f'{m}\t{i}\t{line}\t{kind}')
    mods.add(m)
expected={'all-imports.tsv':'\n'.join(edges)+'\n','all-stock-roots':'\n'.join(sorted(stock))+'\n'}
for f,txt in expected.items():
    if sys.argv[1:]==['--record']: Path(f).write_text(txt)
    else: assert Path(f).read_text()==txt,f
assert len(rows)==113 and len(set(r['module'] for r in rows))==113
assert set(Path('src').glob('*.lean'))=={Path(row['local']) for row in rows[-35:]}
print('PASS',len(rows),'modules in build order,',len(edges)-1,'import lines,',len(stock),'stock roots')
print('PASS SHA-256, Git blob identity and size of every source')
print('PASS new sources',len(rows[-35:]),'modules,',sum(int(r['bytes']) for r in rows[-35:]),'bytes')
