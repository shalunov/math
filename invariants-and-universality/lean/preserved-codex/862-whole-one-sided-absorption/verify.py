"""Verify the new §8.6.2 source only, with the pinned project objects on LEAN_PATH."""
from pathlib import Path
import csv, hashlib, os, re, shutil, subprocess, sys

root = Path(__file__).resolve().parent
os.chdir(root)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def git_blob(path):
    b = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def report(*a):
    print(*a,flush=True)
def imports(path):
    return re.findall(r'^import ([\w.]+)', path.read_text(), re.M)

names = Path('source-order.txt').read_text().splitlines()
assert names == ['IU862FinitePrefixes','IU862OneSidedAbsorption']
dirs = [Path(d) for d in os.environ['LEAN_PATH'].split(':') if d]
assert dirs and all(d.is_absolute() for d in dirs)
assert not any((d/(m+'.olean')).exists() for d in dirs for m in names)
assert digest(Path('imports.tsv')) == '7da4573a3869f91630949a58143014a0c2714704df4fcba06b5ab7ac0525d4f6'
with open('imports.tsv') as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
def check_inputs():
    seen = {}
    for r in rows:
        m = r['module']
        assert all(k in seen or k=='Lean' or k.startswith('Mathlib.') for k in filter(bool,r['imports'].split(',')))
        found = [d/(m+'.olean') for d in dirs if (d/(m+'.olean')).exists()]
        assert len(found)==1 and digest(found[0]) == r['olean_sha256'], (m,found)
        assert m not in seen
        seen[m] = r
    assert len(seen)==1323
    assert seen['IU881MartinOuter']['git_blob']=='6566bacaee213ee406b9afed7975ec3596b63e04'
    assert seen['C862Receiver']['git_blob']=='9a16e21f4241bf793c07e66a0109c124bb0b3e99'
    report('BOUND',len(seen),digest(Path('imports.tsv')))
    for m in ['IU823Sem','IU823Scope','IU882Statement','IU881Obstacle','IU881MartinOuter','C862Receiver']:
        r = seen[m]
        report('INPUT',m,r['revision'],r['git_blob'],r['olean_sha256'])
    return set(seen)
seen=check_inputs()
out = root/'checked'
assert sys.argv[1:] in ([],['--check-original-logs'])
parse_only=bool(sys.argv[1:])
if parse_only:
    log_path=Path('run.log')
    original=log_path.read_text().splitlines()
    assert original[0]=='BOUND 1323 '+digest(Path('imports.tsv'))
    report('PARSING ORIGINAL RECEIPTS',digest(log_path))
else:
    out.mkdir()
lib = out/'obj'
if not parse_only:lib.mkdir()
logs = out/'logs'
if not parse_only:logs.mkdir()
env = dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=':'.join(map(str,[lib]+dirs)))
env.pop('LEAN_SRC_PATH',None)
def run(tag,args,cwd=root):
    if parse_only:
        log=logs/(tag+'.log')
        command=' '.join(map(str,['RUN',tag,'cwd',cwd,*args]))
        assert command in original,command
        assert 'EXIT '+tag+' 0 '+digest(log) in original
        report('RECEIPT',tag,digest(log))
        return log.read_text()
    report('RUN',tag,'cwd',cwd,*args)
    result = subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = logs/(tag+'.log')
    log.write_bytes(result.stdout)
    report('EXIT',tag,result.returncode,digest(log))
    if result.returncode:
        report(result.stdout.decode()[:2000])
        sys.exit(1)
    return result.stdout.decode()

for tool in ['lean','leanchecker']:
    report('TOOL',tool,digest(Path(shutil.which(tool))))
v=run('version',['lean','--version'])
assert '4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
opts=['--trust=0','-DwarningAsError=true','-DautoImplicit=false','-j2']
decls=set()
records={}
for i,m in enumerate(names,1):
    p=Path('src',m+'.lean')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|extern|implemented_by|native_decide|sorryAx)\b',p.read_text())
    deps=imports(p)
    assert set(deps)<=seen
    decls.update('IU862.'+a for a in re.findall(r'^theorem (\w+)',p.read_text(),re.M))
    b=git_blob(p)
    h=digest(p)
    if parse_only:assert ' '.join(['SOURCE',m,b,h,','.join(deps)]) in original
    report('SOURCE',m,b,h,','.join(deps))
    o=lib/(m+'.olean')
    tag='build-'+m
    r=run(tag,['lean',*opts,'-o',str(o),p.name],root/'src')
    assert not r and digest(p)==h
    if parse_only:assert ' '.join(['OBJECT',m,digest(o)]) in original
    report('OBJECT',m,digest(o))
    records[m]=[str(i),m,str(p),b,h,digest(o),','.join(deps),digest(logs/(tag+'.log'))]
    seen.add(m)
for m in names:
    tag='kernel-'+m
    r=run(tag,['leanchecker','--verbose',m])
    assert r.strip()=='replaying '+m,r
    records[m].append(digest(logs/(tag+'.log')))
manifest='order\tmodule\tsource\tgit_blob\tsource_sha256\tolean_sha256\timports\tbuild_log_sha256\tkernel_log_sha256\n'+''.join('\t'.join(row)+'\n' for row in records.values())
if parse_only:assert (out/'manifest.tsv').read_text()==manifest
else:(out/'manifest.tsv').write_text(manifest)
ctrl=Path('TerminalAudit.lean')
control_hash=digest(ctrl)
if parse_only:assert ' '.join(['CONTROLLER',str(ctrl),git_blob(ctrl),control_hash]) in original
report('CONTROLLER',ctrl,git_blob(ctrl),control_hash)
s=run('audit',['lean',*opts,ctrl.name])
assert digest(ctrl)==control_hash and not re.search(r'warning:|error:|sorryAx|⋯',s)
terminal='IU862.printed_one_sided_absorption_8_6_2'
assert 'IU881.Freeze.no_failureCode' in s and 'IU862.Client.one_sided_absorption_of_no_failureCode' in s
assert s.count(terminal)>=3
actual=s.split(terminal+'.{u}')[-1].split("'IU862.law_extensionality'")[0]
assert len(actual)>4000 and 'failureCode' not in actual and 'FullHistory' not in actual
for n in ['IU823FO.AD','IU823FO.Model','Martin','Strict','TensorLaw','RowRepresentsDegreeLaw',
          'ActualDegreeFull','FiniteTensorRoster','FullOutcomeGraph','shiftFamily','powerLaw']:
    assert n in actual,n
axnames=re.findall(r'^#print axioms (\S+)',ctrl.read_text(),re.M)
assert len(axnames)==5 and set(axnames)==decls
standard={'propext','Classical.choice','Quot.sound'}
ax=[]
for n in axnames:
    a=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
    assert a,n
    used=set(re.split(r',\s*',a[1].strip())) if a[1] else set()
    # pp.universes prints the universe on the two polymorphic constants.
    assert used<={'propext','Classical.choice.{u}','Quot.sound.{u}'},(n,used)
    used={x.removesuffix('.{u}') for x in used}
    assert used<=standard,(n,used)
    if n==terminal:assert used==standard
    ax.append(n+'\t'+','.join(sorted(used)))
(out/'axioms.tsv').write_text('name\taxioms\n'+'\n'.join(ax)+'\n')
for m,row in records.items():
    assert digest(Path(row[2]))==row[4] and digest(lib/(m+'.olean'))==row[5]
check_inputs()
report('PASS',len(names),'strict builds,',len(records),'named kernel replays,',len(decls),'declarations,',len(ax),'axiom checks')
