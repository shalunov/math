"""Check only this new endpoint and its audits against the specified original objects.

Usage: python3 check.py PINNED_OBJECT_DIRECTORY MATHLIB_DIRECTORY FRESH_OUTPUT
Use Lean 4.35.0 release binaries on PATH. All three paths are directories.
The output directory must be new. No prior source is compiled by this checker.
"""
import csv, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
objects, mathlib, out = map(lambda s: Path(s).resolve(), sys.argv[1:])
out.mkdir()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
    return hashlib.sha1(f'blob {p.stat().st_size}\0'.encode()+p.read_bytes()).hexdigest()
def dump(p, data):
    p.write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n')
def tsv(p):
    return list(csv.DictReader(p.open(), delimiter='\t'))
def file_row(p):
    return dict(file=p.name, git_blob=blob(p), bytes=p.stat().st_size, sha256=sha(p))
flags = '--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
names = (root/'names.txt').read_text().splitlines()
modules = ['Coimport6','IUChapterSixJoins','Fresh6','Kernel6','Axioms6']
rows = tsv(root/'source-order.tsv')
assert len(rows)==429 and len(set(r['module'] for r in rows))==429
def check_pins():
    seen={'Lean'}
    for r in rows:
        n=r['module']
        assert n not in seen and set(filter(None,r['direct_imports'].split(',')))<=seen,n
        assert sha(objects/(n+'.olean'))==r['object_sha256'],n
        seen.add(n)
    assert {x.stem for x in objects.glob('*.olean')}==seen-{'Lean'}
    for n in modules:
        p=root/'src'/(n+'.lean')
        assert set(re.findall(r'^import (\S+)',p.read_text(),re.M))<=seen and n not in seen,n
        seen.add(n)
    for k,z in [('order611',282),('order621',124),('order622',201)]:
        assert [int(r[k]) for r in rows if r[k]]==list(range(1,z+1))
check_pins()
bundle = dict(pins=file_row(root/'source-order.tsv'), checker=file_row(root/'check.py'),
              names=names, sources=[file_row(root/'src'/(n+'.lean')) for n in modules],
              tools={n:sha(Path(shutil.which(n))) for n in ['lean','leanchecker']},
              environment=dict(LEAN_PATH='fresh directory, then the 429 hash-verified imports',
                               LEAN_NUM_THREADS='1', LC_ALL='C.UTF-8'))
dump(out/'inputs.json',bundle)
def run(label,*cmd,stdin=None):
    p = subprocess.run(cmd,text=True,capture_output=True,input=stdin)
    raw=dict(label=label,command=cmd,exit=p.returncode,stdout=p.stdout,stderr=p.stderr)
    if stdin is not None:raw['stdin']=stdin
    with (out/'runs.ndjson').open('a') as f:
        f.write(json.dumps(raw,ensure_ascii=False)+'\n')
    (out/(label+'.log')).write_text(p.stdout)
    print(label, p.returncode, flush=True)
    if p.returncode or p.stderr:
        raise RuntimeError((p.stdout+p.stderr)[:1800])
    return p.stdout
with tempfile.TemporaryDirectory(dir=out) as temp:
    wd=Path(temp)
    os.chdir(wd)
    os.environ.update(LEAN_PATH=os.pathsep.join((temp,str(objects))),LEAN_NUM_THREADS='1',LC_ALL='C.UTF-8')
    v=run('version','lean','--version')
    assert 'version 4.35.0,' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
    assert run('mathlib','git','-C',str(mathlib),'rev-parse','HEAD').strip()=='56a005855ea17e0b0958f73ec801ae140b0a1679'
    text={}
    built=[]
    for n in modules:
        src=root/'src'/(n+'.lean')
        dst=wd/src.name
        obj=wd/(n+'.olean')
        shutil.copyfile(src,dst)
        assert not obj.exists() and sha(dst)==sha(src)
        text[n]=run(n,'lean',*flags,'-o',obj.name,dst.name)
        assert 'warning:' not in text[n] and 'error:' not in text[n]
        built.append(dict(module=n,git_blob=blob(src),source_sha256=sha(src),source_bytes=src.stat().st_size,
                          object_sha256=sha(obj),object_bytes=obj.stat().st_size,
                          direct_imports=','.join(re.findall(r'^import (\S+)',dst.read_text(),re.M))))
        with (out/'bindings.tsv').open('w') as f:
            t=csv.DictWriter(f,list(built[0]),delimiter='\t',lineterminator='\n')
            t.writeheader()
            t.writerows(built)
        if n=='IUChapterSixJoins':
            assert not text[n].strip()
            assert run('stock-kernel','leanchecker','--verbose',n).strip()=='replaying '+n
    for n,label in [('Fresh6','fresh-import'),('Kernel6','named-kernel'),('Axioms6','axioms')]:
        result=run(label,'lean',*flags,'--stdin',stdin=(wd/(n+'.lean')).read_text())
        assert result==text[n]
    for name in names:
        assert re.search(r'^@?'+re.escape(name)+r'(?:\.\{| :)',text['Fresh6'],re.M),name
    assert [l[5:] for l in text['Kernel6'].splitlines() if l.startswith('PASS ')]==names
    ax=re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",text['Axioms6'],re.M)
    assert [n for n,_ in ax]==names
    axioms={}
    for n,line in ax:
        used=line.split('[')[-1][:-1].split(', ') if '[' in line else []
        assert set(used)<={'propext','Classical.choice','Quot.sound'}
        axioms[n]=used
    for t in built: assert sha(wd/(t['module']+'.olean'))==t['object_sha256']
    check_pins()
    dump(out/'result.json',dict(inputs_sha256=sha(out/'inputs.json'),bindings_sha256=sha(out/'bindings.tsv'),
         runs_sha256=sha(out/'runs.ndjson'),axioms=axioms,verified=names))
    print('Checked',len(names),'declarations using',len(rows),'pinned imports.',flush=True)
