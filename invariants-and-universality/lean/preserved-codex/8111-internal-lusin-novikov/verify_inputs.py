from pathlib import Path as P
from hashlib import sha256
import zipfile,csv
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
old = P('../dc')
v0 = old/'IU-8.11.1-DC-internal-projection-and-transfer-4a392044.zip'
assert digest(v0)=='b6ad93fdafb2e986dd14702ca9a185824e12d44b1a6a02fa81bb439e251556f4'
frozen=P('inputs/frozen-source-order.tsv')
with zipfile.ZipFile(v0) as z:
    table=z.read('source-order.tsv')
if not frozen.exists():
    frozen.write_bytes(table)
assert frozen.read_bytes()==table
rows=list(csv.DictReader(frozen.open(), delimiter='\t'))
assert len(rows)==102 and sum(row['origin']=='new' for row in rows)==37
for row in rows:
    m=row['module']
    dc=row['origin']=='new'
    assert dc or row['origin']=='4a3920449e2f988044fcf66924b2bfef306c85f7'
    root=old if dc else P('..')
    assert digest(root/'src'/(m+'.lean'))==row['source_sha256'],m
    assert digest(root/'build'/(m+'.olean'))==row['olean_sha256'],m
    if dc:
        assert digest(root/'logs'/(m+'.log'))==row['strict_log_sha256'],m
        assert digest(root/'logs'/(m+'.kernel.log'))==row['kernel_log_sha256'],m
print('V0',digest(v0))
print('Matched 65 public and 37 DC sources and oleans, 37 strict and kernel receipt pairs.')
