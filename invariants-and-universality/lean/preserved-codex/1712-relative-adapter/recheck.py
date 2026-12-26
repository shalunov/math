"""Recheck the 14 new modules against the pinned nominal import environment."""
import csv,hashlib,os,re,subprocess,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
os.chdir(root)
def digest(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()
rows=list(csv.DictReader(open('receipt/new.tsv'),delimiter='\t'))
assert len(rows)==14 and rows[-1]['module']=='IU1712Products'
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in subprocess.check_output(['lean','--version'],text=True)
strict=['lean','--trust=0','-j1','-DwarningAsError=true']
with tempfile.TemporaryDirectory() as out:
    os.environ.update(LEAN_PATH=out+os.pathsep+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='1')
    for row in rows:
        m=row['module']
        assert digest(row['source_path'])==row['source_sha256']
        subprocess.run(strict+['-R','src','-o',out+'/'+m+'.olean',row['source_path']],check=True)
    text=subprocess.check_output(strict+['receipt/Audit.lean'],text=True)
    axioms={x.strip() for a in re.findall(r'depends on axioms: \[(.*?)\]',text,flags=re.S) for x in a.split(',')}
    assert axioms=={'propext','Classical.choice','Quot.sound'}
    print('Axioms',sorted(axioms))
    mods=[row['module'] for row in rows]
    text=subprocess.check_output(['leanchecker','-v',*mods],text=True)
    print(text)
    assert sorted(re.findall(r'^replaying (\w+)$',text,flags=re.M))==sorted(mods)
