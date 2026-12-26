"""Run with stock Lean and leanchecker on PATH, and public prerequisites in obj/."""
from pathlib import Path
import subprocess,os,re,sys,hashlib,shutil
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
R=Path('receipt')
V=Path('verify')
R.mkdir(exist_ok=True)
V.mkdir(exist_ok=True)
(R/'checks').mkdir(exist_ok=True)
source=Path('src')
deps=Path('obj')
os.environ['LEAN_PATH']=str(V.absolute())+':'+str(deps.absolute())
def call(path,*cmd):
    p=subprocess.run(cmd,capture_output=True, text=True)
    text=p.stdout+p.stderr
    log='CMD '+' '.join(map(str,cmd))+'\n'+text+'\nEXIT '+str(p.returncode)+'\n'
    (R/path).write_text(log)
    if p.returncode: print(log);sys.exit(p.returncode)
    return text
def ver():
    st=call('compiler.log','lean','--version')
    assert '4.35.0' in st and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in st and 'x86_64-unknown-linux-gnu' in st
    (R/'toolchain.sha256').write_text(''.join(sha(shutil.which(f))+'  '+f+'\n' for f in ('lean','leanchecker')))
ver()
modsrc={f.stem:f for f in source.glob('*.lean')}
def imports(f): return re.findall(r'^import +(\S+)',f.read_text(),re.M)
order=[]
def need(n):
    if n in order or n=='IU823Pair':return
    for m in imports(modsrc[n]):need(m)
    order.append(n)
need('CE321AD')
assert set(order)==set(modsrc)
origin=(R/'pins.tsv').read_text().splitlines()[1:]
for line in origin:
    n,path,git,shao,hasho,mods=line.split('\t')
    assert sha(deps/(n+'.olean'))==hasho, n
    assert not (V/(n+'.olean')).exists()
orderfile=R/'source-order.tsv'
orderfile.write_text('module\tpath\timports\tsource_sha256\tolean_sha256\tcompiler_log_sha256\treplay_log_sha256\n')
flags=['-t0','-DautoImplicit=false','-DwarningAsError=true']
theorems=[]
for n in order:
    f=modsrc[n]
    s=sha(f)
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|opaque|partial|sorryAx|native_decide)\b',f.read_text()),n
    o=V/(n+'.olean')
    log='checks/'+n+'.build'
    replay='checks/'+n+'.kernel'
    call(log,'lean',*flags,'-R','src','-o',str(o),str(f))
    assert s==sha(f)
    oh=sha(o)
    out=call(replay,'leanchecker','-v',n)
    assert 'replaying '+n in out and oh==sha(o) and s==sha(f)
    with orderfile.open('a') as af:af.write('\t'.join([n,str(f),','.join(imports(f)),s,oh,sha(R/log),sha(R/replay)])+'\n')
    theorems.extend(re.findall('^theorem +(\\S+)',f.read_text(),re.M))
    print(n,'compiled and replayed',flush=True)
audit=Path('Audit.lean')
sigs=['eqcanon_internal_of_ordinal_projection','from_coherent','common_copy','mixed','well_indexed','compact_shape','realize3','joint_link','Laws.greatest','Laws.stabilize','Laws.down','System.realize','System.recover','System.testIso','System.principal','System.distinguish','rules_exact']
defs=['OrdinalProjection','Copy','Conclusion','Forward','Converse','FiniteRules','OriginalRule','System','Presentation','Iso','BorelLift','Sigma','Well','Full','Small','Tag','ans','Tuple','col','shape','joint']
body='import CE321AD\nset_option pp.universes true\n'+''.join('#check CE321.'+n+'\n' for n in sigs)+''.join('#print CE321.'+n+'\n' for n in defs)+''.join('#print axioms CE321.'+n+'\n' for n in theorems)
audit.write_text(body)
res=call('audit.log','lean',*flags,'-R','.','-o',str(V/'Audit.olean'),str(audit))
out=call('audit.kernel','leanchecker','-v','Audit')
assert 'replaying Audit' in out
deps=re.findall(r"depends on axioms: \[([^\]]*)\]",res)
pure=res.count('does not depend on any axioms')
assert len(deps)+pure==len(theorems),(len(deps),pure,len(theorems))
axioms=set(x.strip().removesuffix('.{u}') for dep in deps for x in dep.split(','))
assert axioms<={'propext','Classical.choice','Quot.sound'},axioms
summary=f'{len(order)} proof modules and one audit module. All compiler and named replay statuses 0.\n{len(theorems)} named theorem audits. Observed axioms {sorted(axioms)}.\nNo admission for the whole printed result. The ordinal-only projection is a premise.\n'
(R/'status.txt').write_text(summary)
print(summary)
