import pathlib,hashlib,sys
for name in ['Basic','Rank']:
    rel='Mathlib/SetTheory/ZFC/'+name+'.lean'
    path=pathlib.Path(sys.argv[1])/rel
    s=path.read_text()
    print(rel,hashlib.sha256(s.encode()).hexdigest())
    t=s.replace('\nmodule\n','\n\n').replace('public import ','import ').replace('@[expose] public section','').replace('import Mathlib.SetTheory.ZFC.PSet\n','import ActualSecondSignedDTwo\n')
    out=pathlib.Path('zfc')/rel
    out.parent.mkdir(exist_ok=True,parents=True)
    out.write_text(t)
for part in ['Mathlib','Mathlib/SetTheory','Mathlib/SetTheory/ZFC']:
    root=pathlib.Path(sys.argv[1]).resolve()/'.lake/build/lib/lean'/part
    for p in root.iterdir():
        if part.endswith('ZFC') and p.name.startswith(('PSet.','Basic.','Rank.')):continue
        dest=pathlib.Path('zfc')/part/p.name
        if not dest.exists():dest.symlink_to(p)
