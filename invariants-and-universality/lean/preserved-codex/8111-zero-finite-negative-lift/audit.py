from pathlib import Path as P
import re
order=['N8111'+x for x in 'First Witness Origin Medium Graph Raw Run Unique Lift Cone Extension Family Result Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Challenge.Negative.'
for m in order[:-1]:
 ns=top+'Challenge.' if m=='N8111Result' else reach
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
checks='''Challenge.negative_finite_lift Challenge.fixed_negative_client Challenge.fixed_announcement
Challenge.Fixed.Announcement.reply_iff Challenge.Run.after Challenge.negative_iff Challenge.rule_reply
Challenge.rule_plain Challenge.project_read'''.split()
checks+=['Challenge.Negative.'+k for k in '''candidateD firstD witnessD first_spec first_iff least_le witness_spec
locate Located.smallest Located.stable begin_at Origin.medium_raw Origin.failure Origin.on_extension Origin.answered
wordD exact_word word_before word_after Origin.maps Origin.at_finish Origin.plain_eq Origin.carried_finish
Origin.carried_eq in_cert Origin.state Origin.tail_rule Origin.run Origin.projects Origin.short fixed_unique
Origin.unique Origin.truncate Origin.lifted mem_cone index_exact lifts_exact cone_up cone_cut Origin.index_get
Origin.lookup Origin.coherent Origin.two_cuts Origin.extends_history Origin.append Origin.family Family.witness_read'''.split()]
prints='''Challenge.Fixed.Matched Challenge.Fixed.FixedOffer Challenge.Rule Challenge.Run Challenge.Failure Challenge.negative
Challenge.missing Challenge.Miss Challenge.residual Challenge.Below'''.split()
prints+=['Challenge.Negative.'+k for k in '''Candidate Available first witness Located Origin cert response medium Answered
row word Lifted cone indices lifts Extends Family'''.split()]
s='import N8111Result\n\n'+''.join('#check '+top+k+'\n' for k in checks)+'\n'+''.join('#print '+top+k+'\n' for k in prints)+'\n#check IU823FO.Machine.least\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/N8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
