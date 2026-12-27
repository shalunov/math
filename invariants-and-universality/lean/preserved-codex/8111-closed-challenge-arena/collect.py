"""Bind the observed successful check and verify exits to the original raw outputs."""
from bind import P,sha,git,read,table,tsv,srcim
order=P('order.txt').read_text().split()
assert len(order)==15 and order[-1]=='H8111Audit'
assert set(order)=={p.stem for p in P('src').glob('*.lean')}=={p.stem for p in P('build').glob('*.olean')}
rows=[]
for m in order:
 f='src/'+m+'.lean'
 src=read(f)
 o=P('build/'+m+'.olean')
 assert o.stat().st_mtime_ns>P(f).stat().st_mtime_ns
 assert P('logs/'+m+'.kernel.log').stat().st_mtime_ns>=o.stat().st_mtime_ns
 obj=o.read_bytes()
 strict=read('logs/'+m+'.log')
 kernel=read('logs/'+m+'.kernel.log')
 assert m=='H8111Audit' or not strict
 assert kernel.strip()==('replaying '+m).encode()
 rows.append(dict(module=m,revision='new',path=f,git_blob=git(src),imports=','.join(srcim(src)),source_sha256=sha(src),olean_bytes=len(obj),olean_sha256=sha(obj),strict_rc=0,strict_log_sha256=sha(strict),kernel_rc=0,kernel_log_sha256=sha(kernel)))
base=table('inputs/imports.tsv')
tsv('receipts.tsv',rows)
tsv('source-order.tsv',base+[{k:r[k] for k in base[0]} for r in rows])
