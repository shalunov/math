from pathlib import Path
import hashlib, csv, re
def git(p):
    raw=p.read_bytes()
    return hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def rows(p): return csv.DictReader(open(p),delimiter='\t')
pre='invariants-and-universality/lean/preserved-codex/'
main='869ad6190eb84223042a6e204229538d9b11579d'
ow='98eb0103e86a6b996354451878131d11a6804c15'
pins={}
for r in rows('../finish/632.tsv'):
    pins[r['module']]=(main,r['path'],r['git_blob'],r['source_sha256'])
for r in rows('../finish/receipts/closure.tsv'):
    pins[r['module']]=(r['revision'],r['public_path'],r['git_blob'],r['sha256'])
for r in rows('deps/PUBLIC-ORDERED-WITNESS-EXT.tsv'):
    pins[r['module']]=(r['input_pin'],r['public_path'],r['git_blob'],r['source_sha256'])
for dir,line in zip(['631-omega-products','631-quotient-dock','631-omega-witness'],Path('deps/REQUIRED-NATIVE.tsv').read_text().splitlines(),strict=True):
    file,blob,digest=line.split()
    pins[file[:-5]]=(ow,pre+dir+'/'+file,blob,digest)
pins['IU631OpenWindow']=(main,pre+'631-open-window/IU631OpenWindow.lean','12bf07c7db642940ca22b6677a1b1db379fdb8f5',sha(Path('deps/IU631OpenWindow.lean')))
mods=Path('modules.txt').read_text().splitlines()
paths=['.','deps','../roster/join','../roster','../src','../finish/deps']
done={}
def visit(m):
    if m in done or m.split('.')[0] in ['Lean','Init','Mathlib','Std','Batteries']: return
    p=next(Path(d,m+'.lean') for d in paths if Path(d,m+'.lean').exists())
    deps=re.findall(r'^(?:public )?import (\S+)',p.read_text(),re.M)
    for a in deps: visit(a)
    if m in mods: rev,path,blob,dig='new',p.name,git(p),sha(p)
    else: rev,path,blob,dig=pins[m]
    assert git(p)==blob and sha(p)==dig,p
    assert rev in ['new','preserved'] or re.fullmatch('[0-9a-f]{40}',rev), (m,rev)
    if rev=='preserved': path=str(p)[3:]
    done[m]=[m,str(p),blob,dig,rev,path,' '.join(deps)]
visit('IU631AProducts')
assert [m for m in done if m in mods]==mods
print('module\tfile\tgit_blob\tsha256\trevision\tpath\timports')
for r in done.values(): print(*r,sep='\t')
