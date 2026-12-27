from pathlib import Path as P
import re
order=['S8111'+x for x in 'Setup States Entry Commit Project Words Selected Graph Read Moves Switch Trace Induction Forced Agree Invariant Edges Finite Result Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Challenge.Phase.'
for m in order[:-1]:
 ns=top+'Challenge.' if m=='S8111Result' else reach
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
checks=[top+k for k in '''Challenge.Fixed.read_prefix Challenge.Positive.region Challenge.Positive.safe_lift
Reachability.attractor Reachability.Stable.strategy Reachability.Stable.lower Reachability.Descending.at_turn
Challenge.Negative.first_iff Challenge.Negative.Origin.family Challenge.Negative.Located.stable
Challenge.Run.after Challenge.rule_plain Challenge.arena_snoc Challenge.second_opponent
Challenge.project_read select_spec'''.split()]
checks+=[k for k,m,d in decl if d=='theorem']
prints=[top+k for k in '''Challenge.Fixed.Shared Challenge.Fixed.Matched Challenge.Positive.Region Challenge.Positive.Clear
Challenge.Positive.Branch Challenge.Positive.Family Challenge.Positive.Lifted Challenge.Negative.Candidate
Challenge.Negative.Origin Challenge.Negative.Family Challenge.Negative.Lifted Challenge.missing
Challenge.Second Challenge.Below Reachability.Stable Reachability.Lower Strategy Obeys'''.split()]
prints+=[k for k,m,d in decl if d in ['def','structure']]
s='import S8111Result\n\n'+''.join('#check '+k+'\n' for k in checks)+'\n'+''.join('#print '+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/S8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
