"""Write one local source and receipt ZIP, then compare every member to disk."""
from review import *
import zipfile
assert __debug__
def inputs():
    priorRows=[]
    for data in [orig,ordinary,retained]:
        for t in data['modules']:
            row={k:t[k] for k in ['module','source_sha256','object_sha256','imports'] if k in t}
            m=t['module']
            if m!='Init':
                f={'CohenModel':book/'lean/preserved-codex/16410-scoped/CohenModel.lean','Candidate':b/'Candidate.lean'}.get(m,P(t.get('source',z/'src'/(m+'.lean'))))
                assert sha(f)==t['source_sha256']
                row.update(source=str(f),source_git_blob=blob(f),bytes=f.stat().st_size)
            priorRows.append(row)
    assert len(priorRows)==len(old)==110
    return priorRows
def pack():
    review()
    ext=out/'literal'
    lit=ext/'Expanded.log'
    val=lit.read_text()
    assert val.endswith('exit 0\n') and '⋯' not in val and 'sorryAx' not in val
    assert ax_status(val,[endpoint])==json.loads((log/'manifest.json').read_text())['axioms']
    assert sha(lit)=='abfdd1a1e34fef66c1d50f534aa5dc17502523cbcb6e8c08dcb382637c2831d7'
    assert sha(log/'manifest.json')=='826615a7eaf6dc75aee149e77f79cc520cdf708c9f4c441895d1cb013b5c53f8'
    files=sorted([*src.glob('*.lean'),*log.iterdir(),*ext.iterdir(),w/'README.md',w/'pooled.py',
                  w/'verify.py',w/'review.py',w/'literal.py',w/'pack.py'])
    base={'scope':'IU §8.2.4 same-model L[p] construction and transfer specialization only',
          'endpoint':endpoint,'entry':entry,'corollary_proved':False,
          'manifest_sha256':sha(log/'manifest.json'),'retained_input_metadata':inputs(),
          'files':{str(f.relative_to(w)):dict(bytes=f.stat().st_size,sha256=sha(f)) for f in files}}
    delta=w/'delta.json'
    content=json.dumps(base,ensure_ascii=False,indent=2)+'\n'
    if delta.exists(): assert delta.read_text()==content
    else:
        with delta.open('x') as x:x.write(content)
    files.append(delta)
    dest=P('original-workspace/IU824_RelativeInner_20261227.zip')
    with zipfile.ZipFile(dest,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for f in files:archive.write(f,str(f.relative_to(w)))
    with zipfile.ZipFile(dest,'r') as archive:
        assert archive.testzip() is None
        assert len(archive.namelist())==len(files)==len(set(archive.namelist()))
        for f in files: assert archive.read(str(f.relative_to(w)))==f.read_bytes()
        assert json.loads(archive.read('delta.json'))==base
    print('delta manifest',sha(delta))
    print('archive',dest,'members',len(files),'bytes',dest.stat().st_size,'SHA-256',sha(dest))
if __name__=='__main__':pack()
