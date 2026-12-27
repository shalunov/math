from pathlib import Path as P
import re
src=[P('src',str(m)+'.lean') for m in P('order').read_text().splitlines()]
audit=P('checks/AbelianAudit1795.lean')
defs=[]
for f in src+[audit]:
 ns=''
 for i,l in enumerate(f.read_text().splitlines(),1):
  if l.startswith('namespace '):ns=l.split()[1]
  m=re.match('^(theorem|def) ([^ ]+)',l)
  if m:defs.append((str(f),str(i),m[1],ns+'.'+m[2]))
assert len(set(d[-1] for d in defs))==len(defs)
P('manifests/delta.tsv').write_text('source\tline\tkind\tname\n'+''.join('\t'.join(d)+'\n' for d in defs))
donors=['Fml.full','Fml.forallV','Fml.existsV','Fml.allIn','Fml.allIndex','Fml.both',
 'Fml.op','Fml.translation','Here.translation','Fml.elementary','Fml.period','Here.period',
 'Fml.omittedGuest','Fml.excluded','Fml.embedding','Fml.hosts','Fml.eligible','Fml.weightLE',
 'Fml.complete','Fml.banach','Here.banach','Fml.clarkson','Fml.comparison','Fml.powerAt',
 'Fml.field','Fml.moduleOver','Fml.metricNorm','Fml.cardinals','continuumTest','statement']
s=audit.read_text().split('-- BEGIN EXPANSIONS')[0].rstrip()+'\n\n-- BEGIN EXPANSIONS\n'
s+=''.join('#print IU1795.Forcing.'+n+'\n' for n in donors)
s+=''.join('#print '+d[-1]+'\n' for d in defs)
s+=''.join('#check @'+d[-1]+'\n' for d in defs if d[2]=='theorem')
s+=''.join('#print axioms '+d[-1]+'\n' for d in defs)
audit.write_text(s)
