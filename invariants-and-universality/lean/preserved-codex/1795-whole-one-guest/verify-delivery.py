#!/usr/bin/env python3
"""Verify all original source/evidence members from the normal published files."""
from hashlib import sha1, sha256
from pathlib import Path, PurePosixPath
import csv
import re

base = Path(__file__).resolve().parent
original_prefixes = (
    (b"@ORIGINAL_BUILD_ROOT@/", b"/workspace/"),
    (b"@ORIGINAL_TMP_ROOT@/", b"/tmp/"),
)
originals = {}
line_cache = {}

def safe(root, path):
    value = PurePosixPath(path)
    if not path or value.is_absolute() or ".." in value.parts:
        raise ValueError(path)
    return root / path

def read(path):
    return safe(base,path).read_bytes()

def ledger_lines(path):
    if not path.startswith("ledger-parts/"):
        raise ValueError(path)
    if path not in line_cache:
        line_cache[path] = read(path).splitlines(keepends=True)
    return line_cache[path]

for manifest in sorted((base/"delivery").glob("*.tsv")):
    with manifest.open(newline="") as f:
        for row in csv.DictReader(f,delimiter="\t"):
            member = row["member"]
            safe(base,member)
            if member in originals:
                raise ValueError(member)
            body = b"".join(read(p) for p in row["paths"].split(";"))
            if row["assembly"] == "line_ranges":
                restored=[]
                for line in body.decode().splitlines():
                    path, start, count = line.split("\t")
                    start, count = int(start)-1, int(count)
                    lines = ledger_lines(path)
                    if start < 0 or count <= 0 or start + count > len(lines):
                        raise ValueError(line)
                    restored.extend(lines[start:start+count])
                body=b"".join(restored)
            elif row["assembly"] != "files":
                raise ValueError(row["assembly"])
            if row["restore_original_build_prefixes"] == "1":
                for mark, prefix in original_prefixes:
                    body = body.replace(mark,prefix)
            if (len(body) != int(row["bytes"])
                or sha256(body).hexdigest() != row["sha256"]
                or sha1(f"blob {len(body)}\0".encode()+body).hexdigest() != row["git_blob"]):
                raise ValueError(f"Original identity mismatch: {member}")
            originals[member]=body

roots={p.split("/")[0] for p in originals if "/" in p}
manifests=["Archive-SHA256SUMS",*(f"{r}/SHA256SUMS" for r in sorted(roots))]
for manifest in manifests:
    parent=PurePosixPath(manifest).parent
    names=set()
    for l in originals[manifest].decode().splitlines():
        m=re.fullmatch(r"([0-9a-f]{64}) [ *](.+)",l)
        if not m:
            raise ValueError(l)
        h,p=m.groups()
        p=p.removeprefix("./")
        safe(base,p)
        if p not in originals:
            p=str(parent/p)
        if p in names or sha256(originals[p]).hexdigest()!=h:
            raise ValueError(f"{manifest}: {p}")
        names.add(p)
    if manifest=="Archive-SHA256SUMS":
        expected={k for k in originals if k.split("/")[0] not in
                  ("IU1795truth","IU1795abelian") and k!=manifest}
    else:
        expected={k for k in originals if k.startswith(str(parent)+"/") and k!=manifest}
    if names!=expected:
        raise ValueError(f"Original manifest membership mismatch: {manifest}")
if len(originals)!=914 or len(manifests)!=13:
    raise ValueError("Incomplete original custody")
print("Verified all 914 original normal members and 13 checksum manifests.")
