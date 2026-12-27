from pathlib import Path as P
import re
order=['P8111'+x for x in 'Region Pruning Success Origin Medium Word Run Lift Domain Family Branch Result Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Challenge.Positive.'
for m in order[:-1]:
 ns=top+'Challenge.' if m=='P8111Result' else reach
 for line in P('src/'+m+'.lean').read_text().splitlines():
  a=re.match(r'^(def|theorem|structure) ([A-Za-z0-9_.]+)',line)
  if a:
   decl.append((ns+a[2],m,a[1]))
   st=ns+a[2] if a[1]=='structure' else None
  elif not line:st=None
  elif st and (f:=re.match(r'^  (\w+) : ',line)):
   decl.append((st+'.'+f[1],m,'projection'))
assert len(decl)==len(set(k for k,_,_ in decl))
P('declarations.tsv').write_text('declaration\tmodule\tkind\n'+''.join('\t'.join(d)+'\n' for d in decl))
checks=[top+k for k in '''Challenge.fixed_announcement Challenge.Fixed.Announcement.reply_iff
Reachability.attractor Reachability.Stable.some_out Reachability.Stable.all_out Reachability.Stable.hit
Challenge.long_miss Challenge.positive_iff Challenge.rule_reply Challenge.rule_plain
Challenge.project_read Challenge.Negative.fixed_unique'''.split()]
checks+=[k for k,m,d in decl if d=='theorem']
prints=[top+k for k in '''Challenge.Fixed.Matched Challenge.Fixed.FixedOffer Challenge.Rule Challenge.Run
Challenge.Success Challenge.Second Challenge.OpponentAll Challenge.positive Challenge.missing Challenge.residual
Challenge.Below Reachability.Stable Reachability.goals'''.split()]
prints+=[k for k,m,d in decl if d in ['def','structure']]
s='import P8111Result\n\n'+''.join('#check '+k+'\n' for k in checks)+'\n'+''.join('#print '+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/P8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
