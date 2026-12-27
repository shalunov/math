from pathlib import Path as P
import re
for stem in ['S223Audit','S223CaptureAudit','S223FactorsAudit']:
 lines=P('receipts/'+stem+'.strict').read_text().splitlines()
 names=re.findall('^#check @(.*)$',P('src/'+stem+'.lean').read_text(),re.M)
 out=[]
 for n in dict.fromkeys(names):
  i=next(i for i,s in enumerate(lines) if re.match(r'^@?'+re.escape(n)+r'(?:\.\{|\s)',s))
  j=next(j for j,s in enumerate(lines) if j>i and s.startswith("'"+n+"' "))
  assert j-i<80,(n,j-i)
  out.extend(lines[i:j+1]+[''])
 P('receipts/'+stem+'.heads').write_text('\n'.join(out))
