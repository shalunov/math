"""Bind warm Lean objects to the public original manifests, without rebuilding."""
import csv,hashlib,pathlib,sys
P=pathlib.Path
prev,base,src,objs=map(P,sys.argv[1:])
def data(p):
    return p.read_bytes()
def sha(p):
    return hashlib.sha256(data(p)).hexdigest()
def blob(p):
    z=data(p)
    return hashlib.sha1(b'blob '+str(len(z)).encode()+b'\0'+z).hexdigest()
def rows(n):
    return list(csv.DictReader((P('public')/n).open(),delimiter='\t'))
for f,b in [('provider-order.tsv','9270c081e2de74ccde3efc75c7830d348cc6d91c'),
            ('providers.tsv','4dd410c64f8c3e5f4c07052cfc18c5faea6d8b80'),
            ('source-order.tsv','a7773ce1725c34791342b026288642b9fe4c4b19'),
            ('SHA256SUMS','a30ddee30e164a0036642201302b380d9fd5009d')]:
    assert blob(P('public')/f)==b
prov={r['module']:r for r in rows('providers.tsv')}
print('module\tpublic_rev\tpublic_source\tgit_blob\tsource_sha256\tolean_sha256\timports')
seen=set()
for old,rs in [(False,rows('provider-order.tsv')),(True,rows('source-order.tsv'))]:
    for r in rs:
        m=r['module']
        if m=='IU881Audit':continue
        pub=('invariants-and-universality/lean/preserved-codex/881-internal/'+r['path'] if old else r['path'])
        rev=('27b75c50b23f008fcf8b1ded20fe73a5fc588121' if old else 'c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32')
        s=(prev if old else src)/(m+'.lean')
        o=(base if old else objs)/(m+'.olean')
        assert sha(s)==r['source_sha256'] and blob(s)==r['git_blob'],s
        info=r if old else prov[m]
        assert sha(o)==info['olean_sha256'],o
        imports=','.join(t.split()[1] for t in s.read_text().splitlines() if t.startswith('import '))
        assert imports==info['imports'],(m,imports,info['imports'])
        assert set(imports.split(',')) <= seen|{'','Lean'},m
        print(m,rev,pub,blob(s),sha(s),sha(o),imports,sep='\t')
        seen.add(m)
assert len(seen)==45
