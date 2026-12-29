from pathlib import Path
import re
files=list(sorted(Path("RR").glob("*.lean")))+[Path(s+".lean") for s in ("ProofInterface","LawProgramBridge","BumpNames","GridBridge","InternalCheck","PrintedCheck")]
lookup={str(f)[:-5].replace("/","."):f for f in files}
def obj(m):return 'build/'+m.replace('.','/')+'.olean'
print('.PHONY: all')
print('all: '+' '.join(obj(x) for x in lookup))
for mod,f in lookup.items():
 txt=f.read_text()
 assert not re.search(r'(?m)^\s*(?:axiom|unsafe|opaque)\s|\b(?:sorry|admit|native_decide)\b',txt),f
 deps=re.findall(r'^import ([\w.]+)',txt,re.M)
 for d in deps:
  if d not in lookup and not d.startswith('Mathlib'):assert Path(obj(d)).is_file(),(d,mod)
 print(obj(mod)+': '+str(f)+' '+' '.join(obj(x) for x in deps if x in lookup))
 print('\t@echo '+mod+'; '+('LEAN_PATH="$$RROOT/build" ' if mod.startswith('RR.Model') or (not mod.startswith('RR.') and mod != "PrintedCheck") else '')+'lean -j2 -DwarningAsError=true -o $@ $< >logs/final/'+mod+'.log 2>&1 || { cat logs/final/'+mod+'.log; exit 1; }')
