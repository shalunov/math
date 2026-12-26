"""Compile and kernel-check only this delta. All imported objects are hash-pinned."""
from pathlib import Path
import subprocess as sp
import os,re,sys,hashlib,json,shutil,tempfile
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
root=Path(__file__).resolve().parent
m=json.loads((root/'manifest.json').read_text())
assert m['checker_sha256']==sha(Path(__file__))
target=Path(sys.argv[1]).resolve()
target.mkdir()
objdirs=list(map(lambda a:Path(a).resolve(),sys.argv[2:]))
flags='--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
runs=[]
def run(*args,stdin=None):
    p=sp.run(args,input=stdin,text=True,capture_output=True)
    record=dict(command=args,exit=p.returncode,stdout=p.stdout,stderr=p.stderr)
    if stdin is not None:record['stdin']=stdin
    runs.append(record)
    print('exit',p.returncode,*args,flush=True)
    if p.returncode or p.stderr:
        write(target/'failed.json',record)
        raise RuntimeError(str(record)[:800])
    return p.stdout
with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    os.chdir(wd)
    os.environ.update(LEAN_PATH=td,LEAN_NUM_THREADS='1',LC_ALL='C.UTF-8')
    ver=run('lean','--version')
    assert m['toolchain'] in ver and 'version 4.35.0,' in ver
    if os.environ.get('MATHLIB_DIR'):
        assert run('git','-C',os.environ['MATHLIB_DIR'],'rev-parse','HEAD').strip()==m['mathlib']
    for d in m['dependencies']:
        name=d['module']
        assert sha(root/'imports'/(name+'.lean'))==d['source_sha256']
        f=name+'.olean'
        src=next(x/f for x in objdirs if (x/f).is_file() and sha(x/f)==d['object_sha256'])
        shutil.copyfile(src,wd/f)
        assert sha(wd/f)==d['object_sha256']
    assert len(list(wd.glob('*.olean')))==len(m['dependencies'])
    objects={}
    for d in m['delta']:
        name=d['module']
        src=root/'src'/(name+'.lean')
        assert sha(src)==d['source_sha256']
        shutil.copyfile(src,wd/src.name)
        data=run('lean',*flags,'-o',name+'.olean',src.name)
        objects[name]=sha(wd/(name+'.olean'))
        if name!='Imported621':assert data==''
    for d in m['delta']:
        name=d['module']
        k=run('leanchecker','--verbose',name)
        assert k.strip()=='replaying '+name,k[:200]
        assert sha(wd/(name+'.olean'))==objects[name]
    fresh=run('lean',*flags,'--stdin',stdin=(wd/'Imported621.lean').read_text())
    assert fresh==data
    (target/'fresh-import.txt').write_text(fresh)
    names=[n for d in m['delta'] for n in d['theorems']]
    ax=re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",fresh,re.M)
    assert [n for n,_ in ax]==names and len(set(names))==m['new_count']
    allowed={'Classical.choice','propext','Quot.sound'}
    counts={}
    for name,entry in ax:
        assert re.search(r'^@?'+re.escape(name)+r'(?:\.\{| :)',fresh,re.M),name
        v=re.sub(r'\.\{[^}]*\}','',entry)
        vals=v.split('[')[-1][:-1].split(', ') if '[' in v else []
        assert set(vals)<=allowed
        counts[v]=counts.get(v,0)+1
    for d in m['dependencies']:
        assert sha(wd/(d['module']+'.olean'))==d['object_sha256']
    receipt=dict(manifest_sha256=sha(root/'manifest.json'),tools={n:sha(Path(shutil.which(n))) for n in ['lean','leanchecker']},environment=dict(LEAN_PATH='isolated temporary directory with only the 91 listed dependency objects and new modules',LEAN_NUM_THREADS='1'),objects=objects,runs=runs,axioms=counts,fresh_sha256=sha(target/'fresh-import.txt'))
    write(target/'original.json',receipt)
    print('complete',len(objects),'strict compilations and named module checks',len(names),'theorem audits',counts)
