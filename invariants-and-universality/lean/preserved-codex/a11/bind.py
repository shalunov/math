"""Verify original selectors and emit dependency tables, without writing to any repository."""
from pathlib import Path
import hashlib, json, re, subprocess, sys
def run(*cmd):
    return subprocess.check_output(cmd)
def git(repo, *args):
    return run("git", "-C", str(repo), *args)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def oid(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def matches(repo, rev, file, expected):
    key = rev+":"+file
    print("git", "-C", repo, "rev-parse", key)
    actual = git(repo, "rev-parse", key).decode().strip()
    print(actual)
    assert actual == oid(expected), key
    print("git", "-C", repo, "show", key, "| compare bytes")
    assert git(repo, "show", key) == expected, key
    print("exact", len(expected), sha(expected))
def table(file, fields, rows):
    text = "\n".join("\t".join(map(str,row)) for row in [fields,*rows]) + "\n"
    Path(file).write_text(text, encoding='utf-8')
    print("manifest", file, len(rows), sha(text.encode()))
public, paper = sys.argv[1:3]
pin = "474ac0d1f3a26e03f05590e28c488c83ed6ed185"
orig = "6fcbf322f7427c66d562949b1380a8b2cf5c36c9"
lean = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
math = "56a005855ea17e0b0958f73ec801ae140b0a1679"
assert run("lean","--githash").decode().strip() == lean
packages = {p['name']:p for p in json.loads(Path('lake-manifest.json').read_text())['packages']}
assert packages['mathlib']['rev'] == math
for name, p in packages.items():
    root = Path('.lake/packages') / name
    head=git(root,'rev-parse','HEAD').decode().strip()
    assert head == p['rev']
    assert not git(root,'status','--porcelain','--untracked-files=no')
    print("package", name, head, p['url'], "tracked clean")
exact = {
'IUGHDimension': (697,'9beef4dc76371050e6691de7347deef687756bcc6eedd03d0c3d8550ade07750'),
'IUGHGraphCode': (769,'1633f35ef7d99bda5cf1c582546e431d012b69813c2493b9cc8a7f72b7205147'),
'IUGHCompleteness': (2600,'e400d0230a955f5620e01c4da0f8d760bf040b23247abec49e8f7fd36c363e8b'),
'IUBadForestEnd': (1477,'02f9a78d22ee18663466fd2b5b0cc483f1b1cdf5bf40bfb3cc34db7a38d33739'),
'IUAppendixA11': (3779,'bc489077808c6f4ee810cb1bbca7c5ff8c444e0e009bac6af5312665f0d92ed5')}
pinned = {'public/'+k:v for k,v in [line.split('\t') for line in Path('public.list').read_text().splitlines()]}
base='invariants-and-universality/lean/'
others = {k:base+k for k in ('lakefile.toml','lean-toolchain','lake-manifest.json')}
others.update({'LICENSE':'LICENSE','LeanPool-LICENSE':base+'preserved-pro/9416/licenses/LeanPool-LICENSE'})
others['original/iu-viii-appendix.tex']='invariants-and-universality/Source/iu-viii-appendix.tex'
selectors=[]
for k,v in {**pinned,**others}.items():
    manuscript = k.startswith('original/')
    rev,repo = (orig,paper) if manuscript else (pin,public)
    b=Path(k).read_bytes()
    matches(repo,rev,v,b)
    selectors.append((k,'https://github.com/shalunov/math',rev,v,oid(b),len(b),sha(b)))
table('selectors.tsv',('file','repository','commit','path','git_blob','bytes','sha256'),selectors)
sources=[]; edges=[]; known={}; external={}
order=Path('order.txt').read_text().splitlines()
assert len(order)==len(set(order))
assert set(order)=={str(p) for root in ('public','src') for p in Path(root).rglob('*.lean')}
assert set(pinned)==set(p for p in order if p.startswith('public/'))
for i,f in enumerate(order,1):
    p=Path(f)
    b=p.read_bytes()
    mod='.'.join(p.with_suffix('').parts[1:])
    assert mod not in known
    kind='public' if f in pinned else 'supplied' if mod in exact else 'audit' if mod=='AuditA11' else 'new'
    if kind=='supplied':
        assert exact[mod]==(len(b),sha(b))
        print("supplied",f,len(b),sha(b))
    if kind!='public':
        assert b.endswith(b'\n') and b'\r' not in b
    sources.append((i,mod,f,kind,len(b),len(b)-len(b.rstrip(b'\n')),sha(b),oid(b)))
    for line_no,line in enumerate(b.decode().splitlines(),1):
        m=re.match(r'^(?:public )?(?:meta )?import (?:all )?([.a-zA-Z0-9_]+)',line)
        if not m:continue
        dep=m.group(1)
        if dep in known:
            j,path,digest=known[dep]
            edges.append((i,mod,line_no,line,dep,j,path,digest))
        else:
            if dep not in external:
                pkg={'Std':'lean4','Qq':'Qq','Lean':'lean4','Mathlib':'mathlib','Batteries':'batteries','Aesop':'aesop'}[dep.split('.')[0]]
                path=dep.replace('.','/')+'.lean'
                if pkg=='lean4':
                    path='src/lean/'+path
                    prefix=Path(run('lean','--print-prefix').decode().strip())
                    data=(prefix/path).read_bytes()
                    url='https://github.com/leanprover/lean4'
                    rev=lean
                    gitpath=path.replace('src/lean/','src/',1)
                else:
                    url=packages[pkg]['url']; rev=packages[pkg]['rev']
                    root=Path('.lake/packages') / pkg
                    data=(root/path).read_bytes()
                    matches(root,rev,path,data)
                    gitpath=path
                external[dep]=(pkg,url,rev,gitpath,oid(data),len(data),sha(data))
            e=external[dep]
            edges.append((i,mod,line_no,line,dep,'-',e[0]+':'+e[3],e[-1]))
    known[mod]=i,f,sha(b)
assert set(exact).issubset(known)
table('sources.tsv',('order','module','file','origin','bytes','trailing_LF','sha256','git_blob'),sources)
table('imports.tsv',('order','importer','line','literal_import','dependency','dependency_order','source','sha256'),edges)
table('external.tsv',('module','package','repository','commit','path','git_blob','bytes','sha256'),[(k,*v) for k,v in sorted(external.items())])
print('all original selectors, literal dependencies and supplied files verified')
