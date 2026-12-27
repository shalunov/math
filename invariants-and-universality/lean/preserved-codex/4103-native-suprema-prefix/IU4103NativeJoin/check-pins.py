from pathlib import Path
import csv, hashlib, re
entries = list(csv.DictReader(Path('public-source-pins.tsv').read_text().splitlines(), delimiter='\t'))
done={'Init'}
for r in entries:
    name=r['module']
    origin=Path('../IU4103Proof' if r['mode']=='existing' else 'imports')
    src=(origin/(name+'.lean')).read_bytes()
    actual=hashlib.sha1(f'blob {len(src)}\x00'.encode()+src).hexdigest()
    assert actual==r['git_blob'],(name,actual)
    assert all(i in done for i in re.findall('^import (\\w+)',src.decode(),re.M)),name
    if r['mode']=='existing':
        assert (origin/(name+'.olean')).is_file()
    done.add(name)
print(len(done)-1,'public blobs and import order match')
