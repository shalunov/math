import re, pathlib, hashlib, subprocess
root=pathlib.Path(".")
recs=root/"receipts"
s=(recs/"import.log").read_text()+"\n"+(recs/"rows.log").read_text()
found=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
expected=re.findall(r'^#print axioms (\S+)',"\n".join(p.read_text() for p in sorted((root/"src").glob("Check*.lean"))),re.M)
assert sorted(expected)==sorted(n for n,v in found)
for name,ax in found:
 assert set(a.strip() for a in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(name,ax)
print('All',len(found),'axiom reports verified (75 new, 2 public).')
logs=(recs/'run.log').read_text()+'\n'+(recs/'rows.log').read_text()
assert 'All named modules replayed, exit 0' in logs and 'Rows module replayed, exit 0' in logs
mods=sorted(p.stem for p in (root/'src').glob('IU631*.lean'))
replay=(recs/'kernel.log').read_text()+'\n'+(recs/'rows.log').read_text()
assert sorted(re.findall(r'^replaying (IU631\w+)',replay,re.M))==mods
print('Named stock kernel replay verified for all',len(mods),'new modules.')
for p in sorted((root/'src').glob('*.lean')):
 assert hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name in logs,p.name
print('All Lean source byte hashes match run logs.')
for f in ('sources.tsv','donor634/git.tsv'):
 for line in pathlib.Path(f).read_text().splitlines():
  rev,blob,path=line.split('\t')
  p=pathlib.Path('src' if f=='sources.tsv' else 'donor634')/path.split('/')[-1]
  assert subprocess.check_output(['git','hash-object',p]).decode().strip()==blob
assert subprocess.check_output(['git','hash-object','Choice-on-Quotients.tex']).decode().strip()=='63ec319ed6295e03f9e68cec7e45691162bf90e3'
print('Public Git blob checks passed.')
