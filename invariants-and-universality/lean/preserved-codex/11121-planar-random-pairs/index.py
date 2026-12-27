from pathlib import Path as P
import re
root=P(__file__).resolve().parent
mods=[]
def visit(m):
    if m in mods:return
    p=root/'src'/(m+'.lean')
    if not p.is_file():return
    for d in re.findall(r'^import (\w+)',p.read_text(),re.M):visit(d)
    mods.append(m)
for p in sorted((root/'src').glob('*.lean')):
    if p.stem!='IU11121PairAudit':visit(p.stem)
pos=[]
for m in mods:
    for i,line in enumerate((root/'src'/(m+'.lean')).read_text().splitlines(),1):
        hit=re.match(r'^(theorem|def|structure) ([\w.\x27]+)',line)
        if hit:pos.append((m+'.lean',i,hit[1],'IU11121.ProductSpace.'+hit[2]))
names=[a[-1] for a in pos]
assert len(set(names))==len(names)
(root/'named.txt').write_text(''.join(n+'\n' for n in names))
(root/'positions.tsv').write_text(''.join('\t'.join(map(str,row))+'\n' for row in pos))
(root/'modules.txt').write_text(''.join(m+'\n' for m in mods+['IU11121PairAudit']))
printed=['IU16410.ZFCModel','IU16410.ConZFC','IU16410.Sets.Map','IU16410.Sets.InjOn','IU11121.Cut','IU11121.Probability','IU11121.BorelI','IU11121.Leb','IU11121.Cylinder','IU11121.FairProduct','IU11121.RandomOver','IU11121.ProductSpace.Construction','IU11121.ProductSpace.Data','IU11121.ProductSpace.Randomized','IU11121.ProductSpace.Factor','IU11121.RealizationSpectra','IU11121.ThreeModels']
audit='import '+mods[-1]+'\nset_option pp.fullNames true\nset_option pp.universes true\nset_option format.width 120\n'
audit+=''.join('#print '+n+'\n' for n in printed)
for _,_,kind,n in pos:
    audit+=('#check ' if kind=='theorem' else '#print ')+n+'\n#print axioms '+n+'\n'
(root/'src/IU11121PairAudit.lean').write_text(audit)
print(len(mods),len(names),mods[-1])
