"""Verify that the original receipts bind every new source, cached object, and name."""
from pathlib import Path
from hashlib import sha256, sha1
import re, csv


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def blob(p):
    b = p.read_bytes()
    return sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def line(p):
    return digest(p)+'  '+str(p)


def check(cond, detail):
    if not cond:
        raise ValueError(detail)


modules = Path('modules.txt').read_text().splitlines()
check(len(modules)==32 and len(set(modules))==32, 'wrong module roster')
seen=[]
logs={}
for tag in ['inputs','strict','kernel','audit']:
    f = Path('logs',tag+'.log')
    data = f.read_text()
    check('error:' not in data and 'warning:' not in data and (tag=='strict' or data.endswith('exit=0\n')), tag)
    if seen:
        check(line(seen[-1]) in data, 'broken receipt link to '+str(seen[-1]))
    seen.append(f)
    logs[tag]=data
    print(line(f))

check(Path('logs/telescopes.log').read_text() in logs['inputs'],'telescope print changed')
check(logs['kernel'].count('exit=0') == logs['strict'].count('exit=0') == len(modules),'command count')
check(re.findall(r'^replaying (.+)$',logs['kernel'],re.M)==modules,'named kernel roster mismatch')
check(line(Path('Audit.lean')) in logs['audit'],'audit source')
for f in ['Audit.lean','inputs.py','check.sh','modules.txt','Telescopes.lean']:
    check(line(Path(f)) in logs['inputs'], f)
prev='IU863Borel'
order=['module\tarchive_source\tgit_blob\tsource_sha256\tobject_sha256\timports']
for mod in modules:
    p=Path('src',mod+'.lean')
    q=Path('obj',mod+'.olean')
    check(p.read_text().splitlines()[0]=='import '+prev, mod)
    check(line(p)+'\n+ lean -R src -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o '+str(q)+' '+str(p)+' \nexit=0\n'+line(q) in logs['strict'],mod+' strict')
    check(line(p)+'\n'+line(q)+'\n+ leanchecker --verbose '+mod+' \nreplaying '+mod+'\nexit=0\n' in logs['kernel'],mod+' checker')
    check(line(p) in logs['audit'] and line(q) in logs['audit'],mod+' audit')
    order.append('\t'.join([mod,'second/'+str(p),blob(p),digest(p),digest(q),prev]))
    prev=mod
names=re.findall(r'^#print axioms (.+)$',Path('Audit.lean').read_text(),re.M)
check(len(set(names))==len(names)==418,'declaration count')
owners=re.findall(r'^(\S+) owned by (\S+)$',logs['audit'],re.M)
check([k for k,v in owners]==names and {v for k,v in owners}==set(modules),'ownership')
axioms=set()
for n in names:
    msg="'"+n+"'"
    if msg+' does not depend on any axioms' in logs['audit']:
        continue
    u=re.search(re.escape(msg)+r' depends on axioms:\s*\[([^\]]+)\]',logs['audit'])
    check(bool(u),n+' missing axiom receipt')
    axioms.update(a.strip().removesuffix('.{u}') for a in u[1].split(','))
check(axioms=={'propext','Classical.choice','Quot.sound'},str(axioms))
check('IU863.printed_inverse_fibers_8_6_3 absent (partial)' in logs['audit'],'unexpected endpoint')
Path('order.tsv').write_text('\n'.join(order)+'\n')
print(line(Path('order.tsv')))
print(len(modules),'strict successes and separate named kernel successes')
print(len(names),'declaration ownership and axiom checks, union =', ', '.join(sorted(axioms)))
print('Second assertion remains open. Final endpoint absent.')

