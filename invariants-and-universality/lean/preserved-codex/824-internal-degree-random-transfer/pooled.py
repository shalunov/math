"""Check local frozen imports, their receipts and public identifiers without proof replay."""
import hashlib, json, re, subprocess, sys
from pathlib import Path as P
assert __debug__
w=P(__file__).resolve().parent
z=w.parent
r=z/'relative'
a=z/'ordinary'
g=z/'selector'
b=P('original-workspace/scratch/brief')
book=b/'book/invariants-and-universality'
sha=lambda f:hashlib.sha256(P(f).read_bytes()).hexdigest()
def blob(f):
    f=P(f)
    return hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()
prev=r/'checked/receipts/manifest.json'
assert sha(prev)=='826615a7eaf6dc75aee149e77f79cc520cdf708c9f4c441895d1cb013b5c53f8'
retained=json.loads(prev.read_text())
prior={P(k):v for k,v in retained['prior_manifests'].items()}
prior[prev]=sha(prev)
orig,early,ordinary,selection,relative=[json.loads(f.read_bytes()) for f in prior]
old={x['module']:x['object_sha256'] for m in [orig,ordinary,selection,relative] for x in m['modules']}
pins={
'824-relative-inner-model/src/Relative824.lean':dict(commit='052a8760a2de3c14d9523ef2d5706efcf780f786',git_blob='c992e22d908a4c47a5e2cee4e61dee62bfa46387',file=str(r/'src/Relative824.lean')),
'824-selector-transfer/src/Selector824.lean':dict(commit='cf180f7579399e1e172be3c405feeb0e16a6183e',git_blob='cec924589fbf9e0b5734c331cdba451dded1df6a',file=str(g/'src/Selector824.lean'))}
def pooled():
    for f,d in prior.items(): assert sha(f)==d
    assert sha(r/'review.py')=='3e6e8d9f9756d7127d613508b19f1328859adfa44aa291f3a10437491298acad'
    for x in pins.values():
        assert blob(x['file'])==x['git_blob']
    print(subprocess.check_output([sys.executable,'-B',str(r/'review.py')],text=True).strip())
    print('Frozen module count',len(old))
    print('Nominal imports',json.dumps(pins,sort_keys=True))
    print('Hash review only')
if __name__=='__main__':pooled()
