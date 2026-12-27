from pathlib import Path as P
import re
files=sorted(p for p in P('src').glob('*1796.lean') if not p.stem.startswith('Audit'))
assert len(files)==31
for f in files:
 for ext in ['.kernel','.log']:
  log=(P('logs')/(f.stem+ext)).read_text()
  assert log.endswith('exit 0\n') and 'warning:' not in log,f
t=P('../Embedding1796/src/AuditEmbedding1796.lean').read_text()
s='import OrdinaryReadout1796\n\n'
pref='IU1796.OrdinaryGroups.'
deps='IU1794.Extension.Internal.interpretation IU1794.Extension.Internal.Ordinary.evaluate_all IU1794.Extension.Internal.Ordinary.present_filter IU1794.Extension.Internal.Ordinary.byNames_eq IU1796.Groups.graph_mem IU1796.WordHost.joint_lists IU1796.WordHost.embeddings_17_9_6'.split()
for d in deps:s+='#check '+d+'\n'
defs='SameGround Edges MapsIn Indexed SetGroup SetTopology AtOne Generated ContinuousProduct ContinuousInverse Identities CountableBase OrdinaryGroup Corresponds RealizesAll CodedGroups SetEmbedding ReceivesOrdinary ListIn OrdinaryLists FourLists TestsAgree DiagramValues Results FieldAt JointOrdinary'
for d in defs.split():s+='#print '+pref+d+'\n'
ax=[pref+d for f in files for d in re.findall(r'(?m)^(?:theorem|lemma) ([^ ]+)',f.read_text())]
for d in ax:s+='#check '+d+'\n#print axioms '+d+'\n'
s+='\n'+re.sub('  let mods := .*','  let mods := #['+', '.join(chr(96)+f.stem for f in files)+']',t[t.index('open Lean in\nrun_cmd do'):])
print(len(ax))
P('src/AuditOrdinary1796.lean').write_text(s)
