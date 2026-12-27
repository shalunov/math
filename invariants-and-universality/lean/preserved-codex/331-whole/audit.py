from pathlib import Path
import re
for file,decl in [('fresh.log','theorem'),('definitions.log','(?:def|structure)')]:
 text=Path('receipts/'+file).read_text()
 assert '\nexit=0\n' in text and 'error:' not in text and 'warning:' not in text
 found=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text,re.M)
 want=[]
 for p in Path('delta').glob('*.lean'):
  ns='IU331' if p.name!='IU331Ordinary.lean' else 'InvariantsUniversality.Universal'
  want.extend(ns+'.'+x for x in re.findall('^'+decl+' ([^ (]+)',p.read_text(),re.M))
 assert sorted(want)==sorted(x for x,_ in found)
 ax={a for _,s in found for a in s.split(', ') if a}
 assert ax in ({'propext','Classical.choice.{u}','Quot.sound.{u}'},{'propext','Classical.choice','Quot.sound'})
 print(file,'source names',len(want),'verified',len(found),'axiom-free',sum(not s for _,s in found),'axiom union (raw)',sorted(ax))
 for x,s in found:
  if '3_3_1_' in x:print(x,'=',s)
