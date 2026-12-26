from pathlib import Path
import re, hashlib
old = set(Path('modules.txt').read_text().splitlines())
modules = []
def add(module):
    if module in modules or module == 'Init' or module in old:
        return
    src = Path(module+'.lean').read_text()
    for imp in re.findall(r'^import (\w+)',src,re.M):
        add(imp)
    modules.append(module)
add('IU4103Join')
audit = ['import IU4103Join','set_option autoImplicit false','set_option relaxedAutoImplicit false',
         'set_option pp.universes true']
for name in ['target','simultaneous','PrefixGeometry','rowMono','covers','coversOrd','countableWOReals','countablyManyNoMaxTargets','wellOrderable','exceptional','recipe','offer','fits','queryWin','blocked','obstruction','binaryInjection','legalPlay']:
    audit.append('#print IU4103.'+name)
for m in modules:
    stack=[]
    for line in Path(m+'.lean').read_text().splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            stack.pop()
        q=re.match(r"^(theorem|def|structure|inductive) ([\w']+)",line)
        if q:
            name='.'.join(stack+[q[2]])
            if q[1]=='theorem':
                audit.append('#check '+name)
            audit.append('#print axioms '+name)
Path('IU4103DeltaAudit.lean').write_text('\n'.join(audit)+'\n')
modules.append('IU4103DeltaAudit')
Path('delta-modules.txt').write_text('\n'.join(modules)+'\n')
names=[m+'.lean' for m in modules]
assert sorted(names+[m+'.lean' for m in old])==sorted(p.name for p in Path('.').glob('*.lean'))
Path('delta-source.sha256').write_text(''.join(hashlib.sha256(Path(p).read_bytes()).hexdigest()+'  '+p+'\n' for p in names))
print(len(names),sum(1 for x in audit if x.startswith('#check ')),sum(1 for x in audit if x.startswith('#print axioms ')))
