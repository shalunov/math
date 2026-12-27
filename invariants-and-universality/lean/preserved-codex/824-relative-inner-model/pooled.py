"""Digest and dependency verification for retained modules, without replay."""
import hashlib, json, re, subprocess, sys
from pathlib import Path as P
assert __debug__
w=P(__file__).resolve().parent
z=w.parent
a=z/'ordinary'
g=z/'selector'
b=P('original-workspace/scratch/brief')
book=b/'book/invariants-and-universality'
sha=lambda f:hashlib.sha256(P(f).read_bytes()).hexdigest()
def blob(f):
    f=P(f)
    return hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()
prior={z/'clean/receipts/manifest.json':'2fc8f9ab3789f7c12255c735c258b7c9c3d8ce0c0d174f0455376ee4eccc22ad',
    a/'check/receipts/manifest.json':'e4aee86cb5c7dedef43ff923faeaa627b3b8c40fe63a284771aa8fd3ecbea4e2',
    a/'final/receipts/manifest.json':'5a4ca5a342777badf07b3ddc3ead4e845e96b2f55ee05f204bc7521bf40fef86',
    g/'checked/receipts/manifest.json':'3ba15908e85d966d5445b91764077ea0a6fdffbf1b1f026198e8de549754dfa1'}
orig,early,ordinary,retained=[json.loads(f.read_bytes()) for f in prior]
old={r['module']:r['object_sha256'] for r in orig['modules']+ordinary['modules']+retained['modules']}
def pooled():
    for f,d in prior.items(): assert sha(f)==d
    assert retained['prior_manifests']=={str(f):d for f,d in list(prior.items())[:-1]}
    assert sha(g/'verify.py')==retained['verification_sha256']
    assert sha(a/'review.py')==retained['review_sha256']
    assert blob(z/'src/Inner824.lean')=='3da65d5e7726ea3e3bb103ae7263aa3d136b9d9c'
    assert blob(z/'src/Ordinal824.lean')=='a3cd92e05907b235f6231153b7582c5a81d38b23'
    print(subprocess.check_output([sys.executable,str(a/'review.py')],text=True).strip())
    r=g/'checked/receipts'
    for f,d in retained['receipts_sha256'].items():assert sha(r/f)==d
    seen={e['module']:e['object_sha256'] for e in orig['modules']+ordinary['modules']}
    names=[]
    sources=set((g/'src').glob('*.lean'))
    for e in retained['modules']:
        m=e['module']
        assert m not in seen
        f,o=P(e['source']),P(e['object'])
        sources.remove(f)
        assert f.stat().st_size==e['bytes']
        assert sha(f)==e['source_sha256'] and sha(o)==e['object_sha256']
        imp={'Init',*re.findall(r'^import (\w+)$',f.read_text(),re.M)}
        assert {i:seen[i] for i in imp}==e['imports']
        seen[m]=sha(o)
        cc=(r/(m+'.compiler.log')).read_text()
        kk=(r/(m+'.kernel.log')).read_text()
        assert all(s in cc for s in ['-t0','-j1','-DwarningAsError=true',str(f),str(o)])
        assert kk.endswith('replaying '+m+'\n\nexit 0\n') and cc.endswith('exit 0\n')
        names+=e['theorems']
    assert not sources and len(retained['modules'])==28 and seen==old
    audits=(r/'Axioms.log').read_text()
    for n in names:
        match=re.search("^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",audits,re.M)
        assert match and set((match.group(1) or '').split(', '))<={'','propext','Classical.choice.{u}','Quot.sound.{u}'}
    print('All 28 selector modules and',len(names),'theorem audits unchanged. Inner824 and Ordinal824 git blobs match.')
    print('Prior manifests',json.dumps({str(f):d for f,d in prior.items()},indent=2))
if __name__=='__main__': pooled()
