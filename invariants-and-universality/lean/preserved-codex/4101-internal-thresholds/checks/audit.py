from pathlib import Path
import re, sys
modules=Path('changed.txt').read_text().split()
names=[]
for m in modules:
    scopes=[]
    for line in Path('src',m+'.lean').read_text().splitlines():
        if line.startswith('namespace '): scopes.append(line.split()[1])
        if line.startswith('end '): assert scopes.pop()==line.split()[1]
        hit=re.match(r'^(?:def|theorem|structure|instance) (\w+)',line)
        if hit: names.append('.'.join(scopes+[hit[1]]))
assert len(names)==len(set(names))
if len(sys.argv)==1:
    with open('checks/Named.lean','w') as f:
        print('import IU4101Result\nset_option autoImplicit false\nset_option relaxedAutoImplicit false',file=f)
        for name in names: print('#check @'+name+'\n#print axioms '+name,file=f)
        for x in ('Both','Tests','Threshold','Every','Copies','Common','Simultaneous','LocalLifts','RelativeTests','Defect'):
            print('#print IU4101.'+x,file=f)
else:
    log=Path('checks/named.log').read_text()
    stats=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    assert sorted(n for n,_ in stats)==sorted(names), (set(names)-{n for n,_ in stats})
    ax={v.strip() for _,s in stats for v in s.split(',') if v.strip()}
    assert ax <= {'propext','Classical.choice','Quot.sound'}, ax
    print(f'{len(modules)} modules, {len(names)} named declarations, {sorted(ax)}')
    for checker in ['leanchecker','leanchecker-paranoid']:
        lines=Path('checks',checker+'.log').read_text().splitlines()
        assert sorted('replaying '+m for m in modules)==sorted(lines), lines
        print(checker, len(lines),'changed modules replayed')
