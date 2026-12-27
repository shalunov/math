#!/usr/bin/env python3
"""Reconstruct and verify the untouched source and evidence of both original deliveries."""
from pathlib import Path, PurePosixPath
import csv
from hashlib import sha256,sha1
import re
root=Path(__file__).resolve().parent
def read(rel):
    name=PurePosixPath(rel)
    if not rel or name.is_absolute() or '..' in name.parts:
        raise ValueError(rel)
    return (root/rel).read_bytes()
for label,total in [('final',396),('blocks',144)]:
    originals={}
    with (root/f'DELIVERY-{label}.tsv').open(newline='') as f:
        for row in csv.DictReader(f,delimiter='\t'):
            member=row['member']
            if member in originals: raise ValueError(member)
            d=b''.join(read(p) for p in row['paths'].split(';'))
            if row['restore_original_build_prefixes']=='1':
                d=d.replace(b'@ORIGINAL_BUILD_ROOT@/',b'/workspace/').replace(b'@ORIGINAL_TMP_ROOT@/',b'/tmp/')
            g=sha1(f'blob {len(d)}\0'.encode()+d).hexdigest()
            if len(d)!=int(row['original_bytes']) or sha256(d).hexdigest()!=row['sha256'] or g!=row['git_blob']: raise ValueError(member)
            originals[member]=d
    m=originals['SHA256SUMS'].decode().splitlines()
    names=set()
    for l in m:
        h,n=re.fullmatch(r'([0-9a-f]{64}) [ *](.+)',l).groups()
        n=n.removeprefix('./')
        if n in names or sha256(originals[n]).hexdigest()!=h: raise ValueError(n)
        names.add(n)
    if len(originals)!=total or names!=set(originals)-{'SHA256SUMS'}: raise ValueError(label)
    print(f'{label}: {total} exact original members')
