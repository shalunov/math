"""Audits the newly built §8.2.4 closure. Consumes immutable build records."""
from verify import *
entry='CodedBorel824'
main=['Brief824.corollary824','Brief824.inv_c_zf']
def entries():
 assert set(ordered([entry]))==set(files)
 assert all((log/(m+'.json')).exists() for m in files)
 return check([entry])
def ax_status(s,names):
 uses=set()
 for n in names:
  match=re.search("^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",s,re.M)
  assert match,n
  uses.update(x for x in (match.group(1) or '').split(', ') if x)
 assert uses<={'propext','Classical.choice.{u}','Quot.sound.{u}'},uses
 return sorted(uses)
def audit(label,text):
 f=log/(label+'.lean')
 assert not f.exists()
 f.write_text('import '+entry+'\nset_option autoImplicit false\nset_option warningAsError true\nset_option pp.fullNames true\nset_option pp.universes true\nset_option pp.deepTerms true\nset_option pp.maxSteps 4000000\n'+text)
 return run(flags+[str(f)],label+'.log')
def heads(action,names):
 return ''.join('#'+action+' '+n+'\n' for n in names)
def groups():
 es=entries()
 names=[n for e in es for n in e['theorems']]
 defs=[n for e in es for n in e['definitions']]
 assert len(names+defs)==len(set(names+defs))
 assert set(main)<=set(names)
 return names,defs
if __name__=='__main__':
 names,defs=groups()
 print('theorems',len(names),'definitions',len(defs),flush=True)
 print('axioms',ax_status(audit('Axioms',heads('print axioms',names+defs)),names+defs),flush=True)
