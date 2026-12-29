"""Check enclosed evidence without Lean or network access. Use replay.sh to rerun Lean."""
import re, subprocess, tempfile, shutil, sys
from pathlib import Path
from hashlib import sha256
if not __debug__:raise SystemExit('Run without Python optimization.')
base=Path('evidence')
def lines(f):return (base/f).read_text().splitlines()
def items(f):
    rows=[row.split('  ',1) for row in Path(f).read_text().splitlines()]
    table={k:h for h,k in rows}
    assert len(table)==len(rows)
    return table
def verify_inventory():
    p=Path('SHA256SUMS')
    entries=items(p)
    for f,h in entries.items():assert sha256(Path(f).read_bytes()).hexdigest()==h,f
    assert all(str(f) in entries for f in Path('RR').glob('*.lean'))
    providers={str(Path('stock', m.replace('.','/')+'.lean')): h for m,_,h in (row.split('\t') for row in Path('stock.tsv').read_text().splitlines())}
    for f in Path('stock').rglob('*.lean'):
        assert str(f) in providers and sha256(f.read_bytes()).hexdigest()==providers[str(f)], f
    assert all(str(f) in entries for f in Path().glob('*.lean'))
    print(len(entries),'archive entries checked')
verify_inventory()
subprocess.run([sys.executable,'prepare.py'],check=True)
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    for f in ['terms.tsv','Axioms.txt']:shutil.copyfile(base/f,p/f)
    subprocess.run([sys.executable,'atlas.py',str(p)],check=True)
    for f in ['modules.tsv','providers.tsv','reach.tsv','use.tsv']:
        assert (p/f).read_bytes()==(base/f).read_bytes(),f
local=items(base/'LocalObjects.sha256')
mods={s.split('\t')[0] for s in lines('modules.tsv')[1:]}
assert len(local)==456 and set(local)=={'build/'+m.replace('.','/')+'.olean' for m in mods}
for pin in ['object-sha256.txt','WalkObjects.sha256','ExtractionObjects.sha256']:
    for f,h in items('pins/'+pin).items():assert local[f]==h,(pin,f)
assert len(items('pins/StockObjects.sha256'))==182
assert len(items('pins/StockParts.sha256'))==147
for client in ['PrintedCheck','InternalCheck','Endpoint']:
    names=re.findall(r'^#print axioms (\S+)',Path(client+'.lean').read_text(),re.M)
    report=lines(client+'.txt')
    assert not any('sorryAx' in s or 'error:' in s or 'warning:' in s for s in report)
    for name in names:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in report,name
    print(client,len(names),'named axiom inspections')
assert lines('InternalFresh.txt')==['replaying InternalCheck with --fresh','InternalCheck empty kernel replay exit 0']
expected=set('RR.EditionXII RR.Sacks RR.Borel RR.ModelA43 RR.ModelDegreeGraph RR.ModelExtraction RR.ModelJointRecovery RR.ModelRecoveredRun GridBridge BumpNames LawProgramBridge InternalCheck PrintedCheck'.split())
assert set(lines('NamedReplay.txt')[:-1])=={'replaying '+s for s in expected}
assert lines('NamedReplay.txt')[-1]=='Named kernel replay exit 0'
kernel=lines('Kernel.txt')
assert kernel[0]=='456 local modules in the receiving environment'
assert kernel[1]=='54322 declarations in the transitive closure including 5704 local'
assert kernel[2]=='Axioms in the closure: [Quot.sound, Classical.choice, propext]'
assert kernel[3]=='Starting Kernel.Environment.replay with an empty environment'
assert kernel[-1]=='Fresh kernel replay and type comparison exit 0'
for n in 'RR.editionXII_with_Sacks RR.editionXII_A43 RR.editionXII_graph RR.Internal.recovery RR.Internal.extraction RR.Internal.ad RR.Internal.ad_degree RR.Internal.ad_via_law RR.borel RR.borel_degree RR.sacks RR.fixed_index Printed.degrees Printed.exact_sacks Printed.exact_borel Printed.sacks_operator Printed.sacks_program RR.Internal.Cubical.positive_bump_names RR.Internal.Assembly.tape_without_represented RR.Internal.Cubical.tape_program'.split():
    assert 'Checked '+n in kernel,n
assert len(set(lines('StockBuild.txt')))==len(lines('StockBuild.txt'))==182
assert set(lines('StockBuild.txt'))=={v.split('\t')[0] for v in lines('providers.tsv')[1:]}
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in lines('Lean.txt')[0]
print('Strict inventory, clients, provider identities, named kernel replay and both empty-environment receipts verified.')
