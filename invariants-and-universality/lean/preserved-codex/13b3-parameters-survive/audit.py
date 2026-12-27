import re, sys, pathlib
n=sys.argv[1]
src=pathlib.Path('src/'+n+'.lean').read_text()
names=[]
ns=[]
for line in re.sub(r"/-.*?-/","",src,flags=re.S).splitlines():
 if line.startswith('namespace ') and line.split()[1]!='IU.CardinalFoundation.Survival': ns.append(line.split()[1].removeprefix("IU.CardinalFoundation.Survival."))
 elif line.startswith('end ') and ns and line.split()[1].removeprefix("IU.CardinalFoundation.Survival.")==ns[-1]: ns.pop()
 m=re.match(r'^(?:theorem|def|abbrev|lemma|structure) ([\w.]+)',line)
 if m: names.append('.'.join(ns+[m[1]]))
assert len(names)==len(set(names)) and names
p=['import '+n,'set_option pp.universes true']
for x in names:
 name='IU.CardinalFoundation.Survival.'+x
 p+=['#check @'+name,'#print axioms '+name]
p.extend('#print IU.CardinalFoundation.Survival.'+x for x in names)
pathlib.Path('evidence/'+n+'/audit.lean').write_text('\n'.join(p)+'\n')
