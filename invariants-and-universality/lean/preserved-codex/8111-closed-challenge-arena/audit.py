from pathlib import Path as P
import re
order=['H8111'+x for x in 'Prefix Residual Quasi Closed Rules Letters Histories Arena Retention Decision Canonical Fixing Certificates Shell Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
ns='IU8111DC.TreeGame.Challenge.'
for m in order[:-1]:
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
checks='''closed_challenge relative_challenge projection arena_snoc projection_exact
path_letter fixing prefix_fixed parity_fixed inverse_exact canonical_residual
canonical_run left_inverse right_inverse partition payoff_iff decide_at determined_by_prefix
clopen follows_certificate Run.before Run.after Run.question Run.answer
Run.supply Run.append_iff Run.shorten Run.state letter bad_iff_failure failure_exact
success_if_safe failure_of_bad answer_exists exclusive full_second local_turns
second_root Pruned.res Pruned.path_iff Pruned.branch body_res residual_move
res_nested cylinder long_miss complement_code'''.split()
prints='''Shell ClosedPayoff chart alphabet arena Run ValidAt Rule Second OpponentAll Failure
Success Body Miss residual Retains Fixes positive negative payoff'''.split()
s='import H8111Shell\n\n'+''.join('#check '+ns+k+'\n' for k in checks)+'\n'+''.join('#print '+ns+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/H8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
