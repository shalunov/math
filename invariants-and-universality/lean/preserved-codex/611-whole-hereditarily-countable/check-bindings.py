from pathlib import Path
import sys,csv,hashlib,re,subprocess,os
base,bo,inner,io,third,to,po,pub,fourth,fo,fifth,fivo,out = map(Path,sys.argv[1:])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(fourth/'Manifest.sha256')=='f933bf60de86f67338c985e674dcf7aae04f13f4307d20055b2d92592af3b822'
assert sha(fourth/'Inputs.sha256')=='e8060d750fbd27c4d4f0e3ca34f4ea77fffe2ae8459f0c446767dd1e92f0334f'
subprocess.run(['sha256sum','--quiet','--check','Manifest.sha256'],cwd=fourth,check=True)
print('Martin manifest and input list verified',sha(fourth/'Manifest.sha256'),sha(fourth/'Inputs.sha256'),flush=True)
subprocess.run(['python3','check-bindings.py',base,bo,inner,io,third,to,po,pub],cwd=fourth,check=True)
assert sha(fifth/'Manifest.sha256')=='cc8579d7bba7a7c546bc3ad56df9a6069062c400d71eb58b94adb841e02c44cc'
assert sha(fifth/'Inputs.sha256')=='1ec6c7dc5305a35f7b63981566093af0925664d6779aef3658131a79da213e59'
subprocess.run(['sha256sum','--quiet','--check','Manifest.sha256'],cwd=fifth,check=True)
print('Hjorth manifest and input list verified',sha(fifth/'Manifest.sha256'),sha(fifth/'Inputs.sha256'),flush=True)
with Path('Pins.tsv').open() as table:
    for item in csv.DictReader(table,delimiter='\t'):
        if item['kind'].startswith('hjorth-'):
            src=fifth/item['path'].split('611-hjorth-local-genericity-and-od/')[1]
            git=subprocess.check_output(['git','hash-object',str(src)],text=True).strip()
            assert git==item['git_blob']
            print(item['kind'],git,sha(src))
paths=list(map(Path,os.environ['LEAN_PATH'].split(':')))
assert paths[1:]==[fivo,fo,pub,to,po,io,bo] and not list(paths[0].iterdir())
frozen={}
source={}
imports={}
def bind(table,src,obj,total):
    with table.open() as f:rows=list(csv.DictReader(f,delimiter='\t'))
    assert len(rows)==total
    for row in rows:
        m=row['module']
        if m=='IU611DecoderAudit':continue
        if m=='CohenModel' and m in frozen:continue
        assert m not in frozen
        s=src/(m+'.lean')
        srch=sha(s)
        objh=sha(obj/(m+'.olean'))
        assert (srch,objh)==(row['source_sha256'],row.get('object_sha256',row.get('olean_sha256'))),m
        first=next(root/(m+'.olean') for root in paths if (root/(m+'.olean')).exists())
        assert sha(first)==objh,(m,first)
        source[m]=s
        frozen[m]=objh
        if src==fifth:print('Hjorth module',m,srch,objh)
bind(base/'original/bindings.tsv',base/'src',bo,33)
bind(inner/'original/bindings.tsv',inner/'src',io,47)
bind(third/'PublicBindings.tsv',third/'public',po,14)
bind(third/'original/bindings.tsv',third,to,44)
bind(fourth/'Public.tsv',fourth/'public',pub,16)
bind(fourth/'original/bindings.tsv',fourth,fo,27)
assert len(frozen)==179
bind(fifth/'original/bindings.tsv',fifth,fivo,28)
assert len(frozen)==207
modules=Path('Modules.txt').read_text().splitlines()
assert len(modules)==80 and len(set(modules))==80
assert modules[-1]=='IU611FusionAudit'
assert set(modules)=={p.stem for p in Path('.').glob('*.lean')}
prior='IU611Progress'
for m in modules:
    assert m not in source
    s=Path(m+'.lean')
    data=s.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|partial|extern)\b',data),m
    assert re.findall(r'^import (\S+)',data,re.M)==[prior]
    source[m]=s
    prior=m
ordered=[]
active=set()
def walk(m):
    if m in ('Init','Std','Lean') or m in ordered:return
    assert m not in active,m
    active.add(m)
    deps=re.findall(r'^import (\S+)',source[m].read_text(),re.M)
    imports[m]=deps
    for d in deps:walk(d)
    ordered.append(m)
    active.remove(m)
walk(modules[-1])
assert ordered[-80:]==modules and len(ordered)==283
with (fifth/'original/import-order.tsv').open() as table:
    last=list(csv.DictReader(table,delimiter='\t'))
    assert len(last)==204 and last[-1]['module']=='IU611HjorthAudit'
    assert [row['module'] for row in last[:-1]]==ordered[:-80]
    for row in last[:-1]:
        m=row['module']
        assert row['ordered_imports']==','.join(imports[m])
        assert row['source_sha256']==sha(source[m])
        if row['frozen_object_sha256']:assert row['frozen_object_sha256']==frozen[m]
print('Ordered import prefix matches the 203 non-audit modules of the published checkpoint.')
with (out/'import-order.tsv').open('w') as f:
    print('module','source_sha256','frozen_object_sha256','ordered_imports',sep='\t',file=f)
    for m in ordered:print(m,sha(source[m]),frozen.get(m,''),','.join(imports[m]),sep='\t',file=f)
print('Frozen objects checked',len(frozen),'reachable',len(ordered)-len(modules))
print('Prior objects not imported',sorted(set(frozen)-set(ordered)))
print('Ordered non-stock closure',len(ordered),'including',len(modules),'new modules')
