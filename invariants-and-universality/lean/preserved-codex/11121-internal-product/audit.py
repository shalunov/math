"""Read-only source and original receipt check. No builds and no network."""
from pathlib import Path
import hashlib,json,re,sys,zipfile
def check(read):
    def lines(p):return read(p).decode().splitlines()
    def rows(p):return [s.split('\t') for s in lines(p)]
    def digest(data):return hashlib.sha256(data).hexdigest()
    files={}
    for line in lines('SHA256SUMS'):
        h,p=line.split('  ')
        assert p not in files and not p.startswith('/') and '..' not in Path(p).parts
        assert digest(read(p))==h,p
        files[p]=h
    deps=json.loads(read('receipts/imports.json'))
    prov=rows('receipts/providers-in-order.tsv')
    ids={m:(int(n),git,s,obj,int(used)) for m,n,git,s,obj,used in rows('receipts/identity.tsv')}
    assert len(ids)==len(prov)==242
    assert [m for m,*_ in prov]==list(ids)
    old={m:(s,obj) for m,s,obj in rows('base/receipts/build-order.tsv')}
    assert len(old)==204
    for m,(s,obj) in old.items():assert (s,obj)==ids[m][2:4],m
    mods=lines('modules.txt')
    names=lines('named.txt')
    assert len(mods)==38 and len(set(names))==len(names)==293
    order={}
    for m,path,sha,ole in rows('closure.tsv'):
        assert m not in order
        s=read(path)
        git=hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()
        assert ids[m]==(len(s),git,sha,ole,1) and digest(s)==sha,m
        assert path.endswith(m.replace('.','/')+'.lean'),m
        imports=re.findall(r'^(?:public |private )?import (?:all )?([.a-zA-Z0-9_]+)',s.decode(),re.M)
        assert imports==deps[m],m
        assert all(d in order or d.startswith(('Mathlib.','Init.')) for d in imports),m
        order[m]=path
    assert len(order)==143 and list(order)[-38:]==mods
    assert list(order)==[m for m,*_,flag in prov if flag=='1']
    assert set(order.values())=={p for p in files if p.endswith('.lean')}
    used=set()
    def visit(m):
        if m in used:return
        used.add(m)
        for dep in deps[m]:
            if dep in ids:visit(dep)
    visit('IU11121ProductAudit')
    assert used==set(order)
    for m in mods:
        cl=lines('receipts/'+m+'.compiler.txt')
        kl=lines('receipts/'+m+'.kernel.txt')
        assert 'lean -j1 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true' in cl[0]
        assert cl[-1]=='compiler exit 0' and not any('error:' in s or 'warning:' in s for s in cl),m
        assert kl[0]=='leanchecker -v '+m and 'replaying '+m in kl and kl[-1]=='kernel exit 0',m
    ax=json.loads(read('receipts/axioms.json'))
    assert list(ax)==names
    log=read('receipts/IU11121ProductAudit.compiler.txt').decode()
    for n in names:
        match=re.search(r"'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
        assert match,n
        t=re.sub(r'\.\{[^}]*\}','',match.group(1) or '').strip()
        assert ([] if not t else [p.strip() for p in t.split(',')])==ax[n]
        assert set(ax[n])<={'propext','Classical.choice','Quot.sound'}
    print('Verified',len(files),'hashes,',len(order),'ordered sources,',len(mods),'compiler/kernel pairs,',len(ax),'axiom reports')
if __name__=='__main__':
    if len(sys.argv)==2:
        with zipfile.ZipFile(sys.argv[1]) as z:
            assert z.testzip() is None
            assert len(z.namelist())==len(set(z.namelist()))
            check(z.read)
    else:check(lambda p: (Path(__file__).resolve().parent/p).read_bytes())
