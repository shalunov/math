"""Verify public sources without invoking Lean. Print the used paths in build order."""
import csv
import hashlib
from pathlib import Path
import sys


def rows(path):
    return list(csv.DictReader(Path(path).read_text().splitlines(), delimiter="\t"))


def check(source, row):
    b = source.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
    if blob != row["git_blob"] or hashlib.sha256(b).hexdigest() != row["sha256"]:
        raise SystemExit(f"source mismatch in {source}")


def main(repo):
    identity, = [r for r in rows("provenance/input-pins.tsv") if r["package"] == "public254"]
    check(repo / identity["repository_path"], identity)
    check(Path("inputs/source-order.tsv"), identity)
    public = rows("inputs/source-order.tsv")
    needed = {r["module"] for r in rows("provenance/closure.tsv") if r["package"] == "public254"}
    if len(public) != 48 or {r["module"] for r in public} - needed != {"IU254CompleteAudit"}:
        raise SystemExit("incorrect provider inventory")
    paths = []
    for r in public:
        p = repo / r["repository_path"]
        check(p, r)
        if p.stem != r["module"]:
            raise SystemExit(f"invalid module path {p}")
        if r["module"] in needed:
            paths.append(p)
    if len(paths) != 47 or len(needed) != len(paths):
        raise SystemExit("incorrect import inventory")
    for p in paths:
        print(p)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
