"""Verify retained receipts and the local dependency chain without invoking Lean."""
from pathlib import Path
from hashlib import sha256
import json,re,subprocess,sys
base=Path(__file__).resolve().parent
def sha(f):return sha256(Path(f).read_bytes()).hexdigest()
def load(f,d):
    assert sha(f)==d
    return json.loads(Path(f).read_text())
assert __debug__
expected='5a4ca5a342777badf07b3ddc3ead4e845e96b2f55ee05f204bc7521bf40fef86'
final=base/'final/receipts'
j=load(final/'manifest.json',expected)
assert sha(base/'verify_final.py')==j['verification_sha256']
assert sha(base/'warm.py')==j['warm_check_sha256']
early=load(j['earlier_manifest'],j['earlier_manifest_sha256'])
assert sha(base/'verify.py')==early['verification_sha256']
assert j['modules'][:44]==early['modules']
old=load(j['retained_manifest'],j['retained_sha256'])
assert subprocess.check_output([sys.executable,str(base/'warm.py')])==(base/'receipts/warm-before.txt').read_bytes()
for d,m in [(final,j),(Path(j['earlier_manifest']).parent,early)]:
    for receipt,digest in m['receipts_sha256'].items():
        assert sha(d/receipt)==digest
done={e['module']:e['object_sha256'] for e in old['modules']}
files=set((base/'src').glob('*.lean'))
names=[]
for e in j['modules']:
    f,o=Path(e['source']),Path(e['object'])
    files.remove(f)
    assert f.stat().st_size==e['bytes']
    assert sha(f)==e['source_sha256'] and sha(o)==e['object_sha256']
    m=e['module']
    imports={'Init',*re.findall('^import (\\w+)$',f.read_text(),re.M)}
    assert e['imports']=={i:done[i] for i in imports}
    r=o.parent.parent/'receipts'
    cc=(r/(m+'.compiler.log')).read_text()
    kk=(r/(m+'.kernel.log')).read_text()
    assert all(s in cc for s in ['-t0','-j1','-DwarningAsError=true',str(f),str(o)])
    assert 'replaying '+m+'\n' in kk and "['leanchecker', '-v', '"+m+"']" in kk
    assert cc.endswith('exit 0\n') and kk.endswith('exit 0\n')
    assert m not in done
    done[m]=sha(o)
    names.extend(e['theorems'])
assert not files and len(j['modules'])==57 and len(names)==len(set(names))==268
audit=(final/'InspectOrdinary.log').read_text()
assert audit.endswith('exit 0\n')
for n in names:
    m=re.search("^'"+re.escape(n)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",audit,re.M)
    assert m and set((m.group(1) or '').split(', '))<={'','propext','Classical.choice.{u}','Quot.sound.{u}'}
print('Original closure retained. All 57 new sources, objects, named compiler and kernel receipts, 268 theorem audits and dependency hashes verified.')
print('Entry',j['entry'],'manifest SHA256',expected)
