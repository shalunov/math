"""One verified source archive from the locked results."""
from check_archive import check, sha
from pathlib import Path as P
from zipfile import ZipFile,ZIP_DEFLATED,ZipInfo
from io import BytesIO
assert __debug__
w=P(__file__).resolve().parent
out=P('@ORIGINAL_WORKSPACE_ROOT@/IU824_CodedBorel_20261227.zip')
def package():
 assert not out.exists()
 f=[*sorted((w/'src').glob('*.lean')),*sorted((w/'checked/receipts').iterdir()),*sorted((w/'audit').iterdir())]
 for t in ['donor','force']:f+=sorted((w/t/'install').glob('*.log'))
 f+=[w/n for n in ['README.md','check_archive.py','package_delta.py','Graph.lean','verify.py','finish.py','literal.py','pins.py','assemble.py','env','force/resolve.py','force/install.py','donor/index.py','donor/install.py','donor/prepare.py','force/ordered.json','donor/import.log','donor/needed.json','donor/order.tsv','force/providers-in-order.tsv']]
 assert len(f)==len(set(f))
 data={str(p.relative_to(w)):p.read_bytes() for p in f}
 assert sha(data['audit/manifest.json'])=='1dc1359e8079e3cdee1bb3bf3ddf4ff43ddf7c521a0a1b97b236b61493628734'
 data['SHA256SUMS']=''.join(sha(b)+'  '+n+'\n' for n,b in sorted(data.items())).encode()
 stream=BytesIO()
 with ZipFile(stream,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(data.items()):
   info=ZipInfo(n,date_time=(2026,12,27,16,21,0))
   info.external_attr=0o100644<<16
   z.writestr(info,b,compress_type=ZIP_DEFLATED,compresslevel=9)
 stream.seek(0)
 with ZipFile(stream,'r') as z:check(z)
 with out.open('xb') as new:new.write(stream.getvalue())
 assert out.read_bytes()==stream.getvalue()
 print(out,out.stat().st_size,sha(out.read_bytes()))
if __name__=='__main__':package()
