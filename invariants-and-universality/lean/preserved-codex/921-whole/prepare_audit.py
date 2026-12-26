import re
from pathlib import Path
p=Path('src/IU921Printed.lean')
decls=re.findall(r'^(?:theorem|(?:noncomputable )?def|local instance) (\S+) ',p.read_text(),re.M)
decls.append('printed_9_2_1')
assert len(decls)==len(set(decls))==22,decls
prefix='InvariantsUniversality.TypicalConstantSelection.'
with open('receipts/audit.lean','w') as out:
 print('import IU921Printed\nopen InvariantsUniversality.RowPermutation (C Ω μ)\nopen InvariantsUniversality.TypicalConstantSelection\nopen Filter MeasureTheory Set\n',file=out)
 for d in decls:
  k=prefix+('WholeComponents.' if d!='printed_9_2_1' else '')+d
  print('#check '+k+'\n#print axioms '+k,file=out)
 print('#print '+prefix+'printed_9_2_1',file=out)
 print('''#print InvariantsUniversality.RowPermutation.rowLaw
#print InvariantsUniversality.RowPermutation.μ
#print F
#print FieldInvariant
#print Projection
#print fieldRead
#print digitRead
#print LightfaceDelta11
#print Hyperarithmetic''',file=out)
 s=p.read_text().split('theorem printed_9_2_1',1)[1].split(' :=\n  selection_of_labels',1)[0]
 print('\nexample'+s.replace('(hF : FieldInvariant F P)','(hF : InvariantsUniversality.OrbitCompact.FieldInvariant F P)')+' :=\n  printed_9_2_1 P hP hF hK hne',file=out)
