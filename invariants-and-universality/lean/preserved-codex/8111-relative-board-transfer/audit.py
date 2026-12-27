from pathlib import Path as P
import re
order=['K8111Parameter','K8111Family','K8111Rows','K8111Boards','K8111Audit']
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
for m in order[:-1]:
 ns='IU8111DC.'
 for line in P('src/'+m+'.lean').read_text().splitlines():
  if line=='namespace Packed':ns='IU8111DC.Packed.'
  if line=='end Packed':ns='IU8111DC.'
  a=re.match('^(def|theorem|structure) ([A-Za-z0-9_.]+)',line)
  if a:
   decl.append((ns+a[2],m,a[1]))
   st=ns+a[2] if a[1]=='structure' else None
  elif not line:st=None
  elif st and (f:=re.match('^  (\\w+) : ',line)):
   decl.append((st+'.'+f[1],m,'projection'))
assert len(decl)==len(set(k for k,_,_ in decl))
P('declarations.tsv').write_text('declaration\tmodule\tkind\n'+''.join('\t'.join(d)+'\n' for d in decl))
checks=['IU8111DC.boards_in_relative_model','IU8111DC.board_family_in_relative_model','IU8111DC.Packed.relative_parameter','IU8111DC.Packed.copies','IU8111DC.Packed.Copies.game','IU8111DC.Inclusion.inner_game','Brief824.Relative.real_inner_zfc']
prints=['IU8111DC.Packed.'+n for n in ['ambient','modelOf','toGame','binary','relative','inclusion','Origin','Copies']]
s='import K8111Boards\n\n'+''.join('#check '+k+'\n' for k in checks)+'\n'+''.join('#print '+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/K8111Audit.lean').write_text(s)
