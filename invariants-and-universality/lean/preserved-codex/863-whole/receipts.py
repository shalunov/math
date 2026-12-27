"""Offline verification of the final source and original receipts.
With --record, bind the local checked objects and write their order.
With no arguments, verify directly from this delta without any Lean cache.
"""
from pathlib import Path
from hashlib import sha256, sha1
import sys, csv, re

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def blob(path):
    b = path.read_bytes()
    return sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def line(path):
    return digest(path) + '  ' + str(path)

def check(test, reason):
    if not test:
        raise ValueError(reason)

record = sys.argv[1:] == ['--record']
mods = Path('modules.txt').read_text().splitlines()
check(len(set(mods)) == len(mods) == 24, 'module roster')
check({p.stem for p in Path('src').glob('*.lean')} == set(mods), 'source roster')
logs = {}
last = None
for tag in ['inputs','strict','kernel','audit']:
    f = Path('logs',tag+'.log')
    data = f.read_text()
    check('error:' not in data and 'warning:' not in data, tag)
    check(tag == 'strict' or data.endswith('exit=0\n'),tag)
    check(last is None or line(last) in data,tag+' chain')
    logs[tag] = data
    print(line(f))
    last = f
for name in ['modules.txt','check.sh','inputs.py','frozen.tsv','Audit.lean']:
    check(line(Path(name)) in logs['inputs'],name)
manifest = list(csv.DictReader(open('frozen.tsv'),delimiter='\t'))
check(len(manifest)==107 and '107 frozen bindings verified' in logs['inputs'],'frozen roster')
prior = set()
for r in manifest:
    check(set(filter(None,r['imports'].split(','))) <= prior | {'Lean'},r['module'])
    prior.add(r['module'])
    check(r['source_sha256']+' ../'+r['archive_source']+'\n' in logs['inputs'],r['module'])
    check(r['object_sha256']+' ../' in logs['inputs'],r['module'])
check(len(prior)==107,'frozen identities')
check(logs['strict'].count('exit=0\n')==logs['kernel'].count('exit=0\n')==24,'success count')
check(re.findall(r'^replaying (.+)$',logs['kernel'],re.M)==mods,'named kernel roster')
check(line(Path('Audit.lean')) in logs['audit'],'audit source')
prev = 'IU863Excess'
table = ['module\tarchive_source\tgit_blob\tsource_sha256\tobject_sha256\timports']
names = []
for mod in mods:
    p = Path('src',mod+'.lean')
    q = Path('obj',mod+'.olean')
    txt = p.read_text()
    check(re.findall(r'^import (\S+)$',txt,re.M)==[prev],mod+' imports')
    check(mod not in prior,mod)
    check('\t'.join([mod,blob(p),digest(p),prev]) in logs['inputs'],mod+' input binding')
    m = re.search(r'^([0-9a-f]{64})  '+re.escape(str(q))+'$',logs['strict'],re.M)
    check(m is not None,mod+' object identity')
    qline = m[0]
    if record:
        check(line(q)==qline,mod+' cached object')
    cmd = '+ lean -R src -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o '
    check(line(p)+'\n'+cmd+str(q)+' '+str(p)+' \nexit=0\n'+qline in logs['strict'],mod+' strict')
    check(line(p)+'\n'+qline+'\n+ leanchecker --verbose '+mod+' \nreplaying '+mod+'\nexit=0\n' in logs['kernel'],mod+' kernel')
    check(line(p) in logs['audit'] and qline in logs['audit'],mod+' audit')
    for n in re.findall(r'^(?:def|abbrev|theorem|scoped instance|structure) (\S+)',txt,re.M):
        names.append((n[7:] if n.startswith('_root_.') else 'IU863.Labels.Walsh.'+n,mod))
    table.append('\t'.join([mod,'finite/'+str(p),blob(p),digest(p),m[1],prev]))
    prev = mod
check(len(set(names))==len(names)==299,'declaration count')
check(re.findall(r'^(\S+) owned by (\S+)$',logs['audit'],re.M)==names,'ownership')
check(re.findall(r'^#print axioms (.+)$',Path('Audit.lean').read_text(),re.M)==[n for n,_ in names],'axiom query set')
standard = {'propext','Classical.choice','Quot.sound'}
all_axioms = set()
for n, mod in names:
    name = "'"+n+"'"
    if name+' does not depend on any axioms' in logs['audit']:
        continue
    a = re.search(re.escape(name)+r' depends on axioms:\s*\[([^\]]+)\]',logs['audit'])
    check(bool(a),n+' missing axiom list')
    found = {t.strip().removesuffix('.{u}') for t in a[1].split(',')}
    check(found <= standard,n+' unexpected axiom(s) '+str(found-standard))
    all_axioms |= found
    if n=='IU863.printed_inverse_fibers_8_6_3':
        check(found==standard and mod=='IU863InverseComplete','endpoint axioms or ownership')
check('IU863.printed_inverse_fibers_8_6_3.{u} : ∀ (M : IU823FO.Model.{u}), IU863.Printed.{u} M' in logs['audit'],'endpoint type')
path = Path('order.tsv')
if record:
    path.write_text('\n'.join(table)+'\n')
check(path.read_text().splitlines()==table,'new source order')
print(line(path))
print(len(manifest),'unchanged dependencies, identified by source and object digests')
print(len(mods),'strict successes and separate named kernel successes')
print(len(names),'named declarations verified for ownership and axiom dependencies')
print('IU863.printed_inverse_fibers_8_6_3, owner IU863InverseComplete')
print('Axioms across all named declarations:', ', '.join(sorted(all_axioms)))

# The public release retains extension/ for the seven first-clause modules.
# Retain the input log's historical frozen.tsv and resolve the external
# paths here. All hashes and the actual local input paths are unchanged.
base = 'invariants-and-universality/lean/preserved-codex/'
cols = ['module','archive_source','revision','public_path','git_blob','source_sha256','object_sha256','imports']
roster = ['\t'.join(cols)]
for i,r in enumerate(manifest):
    u = r.copy()
    if 68 <= i < 75:
        u['public_path'] = base + '863-internal-diagonal/' + u['archive_source']
    roster.append('\t'.join(u[c] for c in cols))
for r in csv.DictReader(path.open(),delimiter='\t'):
    u = dict(r,revision='this-delta',public_path='-')
    roster.append('\t'.join(u[c] for c in cols))
publication = Path('source-order.tsv')
if record:
    publication.write_text('\n'.join(roster)+'\n')
check(publication.read_text().splitlines()==roster,'publication roster')
print(line(publication))
print('131 modules in source order including seven resolved extension/src paths')
