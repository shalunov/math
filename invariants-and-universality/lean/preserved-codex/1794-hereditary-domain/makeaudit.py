from pathlib import Path
import re
s=['import IUFullNameProducer1794','','set_option autoImplicit false','set_option warningAsError true','open IU1794.Extension.Internal.Ordinary.Total','open Lean','']
records=[]
for module in Path('../order').read_text().splitlines():
 ns=[]
 for line in Path(module+'.lean').read_text().splitlines():
  if line.startswith('namespace '):ns.append(line[10:])
  if line.startswith('end ') and ns:ns.pop()
  m=re.match(r'^(theorem|def|abbrev|structure|inductive|class|instance) ([a-zA-Z0-9_\.]+)',line)
  if m:
   name='.'.join([*ns,m[2]])
   records.append((module,m[1],name))
   s.append('#print axioms '+name)
s += ['#check @'+n for n in ['hereditary_domain_17_9_4','presented_face_domains_17_9_4','Context.raw_range','Context.raw_read','Context.raw_atoms','Context.expanded_range','Context.power_bijection','Context.partitions','Producer.face_spaces','Context.omission','Context.same_length','IU1794.Extension.Internal.Ordinary.ordinary_sets_17_9_4','IU1794.Extension.Internal.Full.face_domain_17_9_4']]
s += ['#print '+n for n in ['Ground','Collection','Separated','Producer','Original','PresentedAxes','FaceDomain','FullSpaces']]
s += ['run_cmd do','  let env ← getEnv','  for n in env.header.moduleNames do','    IO.println s!"module\\t{n}"']
Path('../manifests/declarations.tsv').write_text('module\tkind\tdeclaration\n'+''.join('\t'.join(r)+'\n' for r in records))
Path('AuditFull1794.lean').write_text('\n'.join(s)+'\n')
print(len(records),'declarations',sum(r[1]=='theorem' for r in records),'theorems')
