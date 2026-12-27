import re, sys, pathlib
n=sys.argv[1]
src=pathlib.Path('src/'+n+'.lean').read_text()
names=re.findall(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',src,re.M)
assert len(names)==len(set(names)) and names
p=['import '+n,'set_option pp.universes true']
for x in names:
 name='IU.CardinalFoundation.Silver.'+x
 p+=['#check @'+name,'#print axioms '+name]
p.extend('#print IU.CardinalFoundation.Silver.'+x for x in names)
pathlib.Path('evidence/'+n+'/audit.lean').write_text('\n'.join(p)+'\n')
