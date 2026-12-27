from pathlib import Path as P
import re
order=['Z8111'+x for x in 'Ask Match Reply Guard Step Control Descent Freedom Hit Quasi Reuse Result Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Challenge.Fixed.'
for m in order[:-1]:
 ns=top+'Challenge.' if m=='Z8111Result' else reach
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
checks='''Challenge.fixed_announcement Challenge.fixed_at_ask Challenge.relative_fixed_announcement
Challenge.closed_challenge Challenge.second_root Challenge.answer_exists Challenge.rule_reply
residual_open_reachability Reachability.Stable.strategy Reachability.Stable.lower
Reachability.Descending.at_turn'''.split()
checks+=['Challenge.Fixed.'+k for k in '''announce read_prefix Announcement.same Announcement.match_iff Announcement.extension
Announcement.fair Announcement.original Announcement.respond Announcement.reply_iff Shared.next Shared.agree
seenD activeD guardedD kept_iff Guarded.initial Guarded.snoc_iff through_stem step step_after stem_agreement
pruned first_false Control.parity Announcement.control Control.pruning Control.prefix Control.after_stem
Control.one Control.finite_step Control.inside Control.drop Control.free Control.any_before Control.local_all
Control.forced Control.earlier Control.path_drop Control.hit Control.hit_on_entry Announcement.quasi
Quasi.immediate Shared.fixed FixedOffer.hit_matched'''.split()]
prints='''Strategy Legal Turn Challenge.Second Challenge.Rule Challenge.missing Challenge.Miss
Reachability.Stable Reachability.Descending Reachability.Lower'''.split()
prints+=['Challenge.Fixed.'+k for k in '''Announcement Matched Shared CanAnswer Seen Active Guarded kept Permits
Control Quasi FixedOffer'''.split()]
s='import Z8111Result\n\n'+''.join('#check '+top+k+'\n' for k in checks)+'\n'+''.join('#print '+top+k+'\n' for k in prints)+'\n#check IU8111DC.Reach.no_descent\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/Z8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
