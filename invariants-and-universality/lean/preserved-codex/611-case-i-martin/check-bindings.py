from pathlib import Path
import sys, csv, hashlib, subprocess, re
base, bo, inner, io, third, to, po, pub = map(Path,sys.argv[1:])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
    return subprocess.check_output(['git','hash-object',str(p)],text=True).strip()
def rows(p):
    with Path(p).open() as f:
        return list(csv.DictReader(f,delimiter='\t'))
def verify(p,expected):
    assert sha(p/'Manifest.sha256')==expected, p
    subprocess.run(['sha256sum','--quiet','-c','Manifest.sha256'],cwd=p,check=True)
    print('Verified source manifest',p,expected)
verify(base,'81d476b56f8d54ae8974aa34e96ae4c154ccabfc6261a8c875138d72e8f91782')
verify(inner,'cc49439b3a5ac7d505d19250dcbbefe14ca586bbdae9c26e3d2694c5014106ac')
verify(third,'027a7f8a962fbda815c001aaefc2e7d50afc378ffe0553eb214554fbce538d10')
assert sha(third/'Inputs.sha256')=='ce0e3194e5981a3446fd676a78dac8b953df37e0ddc32b0540f9538e6601b7a8'
bindings={}
srcs={}
def bind(table,src,obj,num):
    table=rows(table)
    assert len(table)==num
    for row in table:
        m,s,h=row.values()
        assert m not in bindings and sha(src/(m+'.lean'))==s, m
        if m=='IU611DecoderAudit':continue
        assert sha(obj/(m+'.olean'))==h,m
        bindings[m]=(s,h)
        srcs[m]=src/(m+'.lean')
        print(m,s,h)
bind(base/'original/bindings.tsv',base/'src',bo,33)
bind(inner/'original/bindings.tsv',inner/'src',io,47)
bind(third/'PublicBindings.tsv',third/'public',po,14)
bind(third/'original/bindings.tsv',third,to,44)
assert len(bindings)==137
assert blob(srcs['IU611NativeOrdinalBind'])=='3c5726c2f0db6379f54d4157e5b922c478930b00'
sources=rows('Sources.tsv')
public=rows('Public.tsv')
assert len(sources)==len(public)==16
for x,y in zip(sources,public):
    m,loc,g,s=x.values()
    assert m==y['module'] and s==y['source_sha256']
    if m=='CohenModel':
        assert bindings[m]==(s,y['olean_sha256'])
    else:
        assert m not in srcs and y['source']=='src/'+m+'.lean'
        srcs[m]=Path('public')/(m+'.lean')
        assert sha(srcs[m])==s and sha(pub/(m+'.olean'))==y['olean_sha256'],m
        assert (Path('deps')/(m+'.log')).read_bytes()==b''
        assert re.findall(r'^import (\S+)',srcs[m].read_text(),re.M)==y['imports'].split(','),m
    assert blob(srcs[m])==g,m
    print('public',m,g,s,y['olean_sha256'])
mods=Path('Modules.txt').read_text().splitlines()
assert len(mods)==27 and len(set(mods))==27
assert set(mods)=={p.stem for p in Path('.').glob('*.lean')}
assert mods[-1]=='IU611MartinAudit'
for m in mods:
    src=Path(m+'.lean')
    code=src.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',code),m
    for dep in re.findall(r'^import (\S+)',code,re.M):assert dep in srcs,dep
    srcs[m]=src
seen=set()
def visit(m):
    if m in seen:return
    seen.add(m)
    for d in re.findall(r'^import (\S+)',srcs[m].read_text(),re.M):
        if d in ('Lean','Std','Init'): continue
        visit(d)
visit(mods[-1])
assert set(mods).issubset(seen) and set(x['module'] for x in public).issubset(seen)
print('Frozen bindings',len(bindings),'new public inputs',len(public)-1)
print('Reachable non-stock modules',len(seen),'including new modules',len(mods))
print('Frozen checked objects outside this import closure',sorted(set(srcs)-seen))
